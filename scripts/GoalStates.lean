import Lean

/-!
# Goal-state extractor

Elaborates a Lean file and prints, as JSON, every tactic step with the goals before and
after it. `scripts/weave.py` uses this to show goal states in the book, so that readers
see what an editor would show beside each line.

Usage: `lake env lean --run scripts/GoalStates.lean Nancago/Primer.lean`
-/

open Lean Elab Meta

structure Step where
  kind : String
  startLine : Nat
  startCol : Nat
  endLine : Nat
  endCol : Nat
  before : List String
  after : List String
  deriving ToJson

def ppGoals (ctx : ContextInfo) (mctx : MetavarContext) (goals : List MVarId) :
    IO (List String) :=
  goals.mapM fun g => do
    let fmt ← ({ ctx with mctx } : ContextInfo).runMetaM {} (ppGoal g)
    return fmt.pretty 90

def steps (fm : FileMap) (tree : InfoTree) : IO (Array Step) :=
  tree.foldInfoM (init := #[]) fun ctx info acc => do
    let .ofTacticInfo ti := info | return acc
    let (some s, some e) := (ti.stx.getPos? true, ti.stx.getTailPos? true) | return acc
    let s := fm.toPosition s
    let e := fm.toPosition e
    return acc.push {
      kind := toString ti.stx.getKind
      startLine := s.line, startCol := s.column, endLine := e.line, endCol := e.column
      before := ← ppGoals ctx ti.mctxBefore ti.goalsBefore
      after := ← ppGoals ctx ti.mctxAfter ti.goalsAfter }

unsafe def main (args : List String) : IO UInt32 := do
  let [path] := args | IO.eprintln "usage: GoalStates <file.lean>"; return 2
  let input ← IO.FS.readFile path
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let inputCtx := Parser.mkInputContext input path
  let (header, parserState, messages) ← Parser.parseHeader inputCtx
  let (env, messages) ← processHeader header {} messages inputCtx
  let commandState := { Command.mkState env messages {} with infoState.enabled := true }
  let s ← IO.processCommands inputCtx parserState commandState
  let fm := inputCtx.fileMap
  let mut out := #[]
  for t in s.commandState.infoState.trees do
    out := out ++ (← steps fm t)
  IO.println (toJson out).compress
  return 0

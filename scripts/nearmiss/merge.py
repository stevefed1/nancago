"""Run every station and merge the hits into one leaderboard, one row per number."""

import json
import re
import sys
from collections import defaultdict

import factory as base
import lemniscate as lem
import stations as st


def key(h):
    m = re.search(r"~ (-?\d+)\s*$", h["claim"])
    if m:
        return "integer " + m.group(1)
    return h["claim"]


def main():
    base.gen_pisot()
    base.gen_modular()
    base.gen_log_inversion()
    base.gen_floor_series()
    base.gen_borwein()
    n_expr = base.gen_grammar(7)
    st.gen_weber()
    st.gen_hauptmoduln()
    st.gen_ramanujan_sato(feed=[640320, 5280, 960, 396, 882, 255, 66, 1584, 300, 4096])
    lem.gen_monomials([int(nm.split("_")[1]) for nm in lem.gen_relations()])
    groups = defaultdict(list)
    for h in base.HITS:
        groups[key(h)].append(h)
    rows = []
    for k, hs in groups.items():
        hs.sort(key=lambda h: -h["score"])
        best = hs[0]
        rows.append(dict(number=k, score=best["score"], S=best["S"], kinds=sorted(
            {h["kind"] for h in hs}), explanations=[
            dict(kind=h["kind"], claim=h["claim"], S=h["S"], C=h["C"], why=h["why"])
            for h in hs]))
    rows.sort(key=lambda r: -r["score"])
    json.dump(dict(expressions=n_expr, rows=rows), open("leaderboard.json", "w"), indent=1)
    for r in rows[:45]:
        kinds = ", ".join(r["kinds"])
        print(f"{r['score']:>13} {r['S']:>12}  {r['explanations'][0]['claim'][:70]:70}  "
              f"[{len(r['explanations'])}: {kinds}]")


if __name__ == "__main__":
    main()

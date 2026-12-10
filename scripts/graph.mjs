// Lays out graphs for scripts/weave.py: reads a JSON list of Graphviz (DOT) graphs on
// stdin and writes a JSON list of their layouts (Graphviz's "json" format) to stdout.
import { instance } from "@viz-js/viz";

let input = "";
for await (const chunk of process.stdin) input += chunk;
const viz = await instance();
const layouts = JSON.parse(input).map((dot) =>
  JSON.parse(viz.renderString(dot, { format: "json", engine: "dot" })));
process.stdout.write(JSON.stringify(layouts));

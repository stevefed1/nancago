// Build-time helper for scripts/weave.py: Markdown prose to HTML, and a check that
// every formula parses in KaTeX (the browser renders them with the same KaTeX).
//
// stdin:  {"markdown": [text, ...], "math": [[tex, display], ...]}
// stdout: {"html": [html, ...], "mathErrors": [[index, message], ...]}

import katex from "katex";
import MarkdownIt from "markdown-it";

const md = new MarkdownIt({ html: true, linkify: false, typographer: false });

let input = "";
process.stdin.setEncoding("utf8");
for await (const chunk of process.stdin) input += chunk;
const { markdown, math } = JSON.parse(input);

const html = markdown.map((text) => md.render(text));
const mathErrors = [];
math.forEach(([tex, display], i) => {
  try {
    katex.renderToString(tex, { displayMode: display, throwOnError: true });
  } catch (e) {
    mathErrors.push([i, String(e.message)]);
  }
});
process.stdout.write(JSON.stringify({ html, mathErrors }));

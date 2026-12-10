// Nancago site behaviour: typeset math, show hover text, show or hide goal states.
// Generated pages load this file; it needs no other server.
"use strict";

document.addEventListener("DOMContentLoaded", () => {
  // Math: each formula is a <span class="math"> holding TeX, typeset by KaTeX.
  if (window.katex) {
    for (const el of document.querySelectorAll("span.math")) {
      const display = el.classList.contains("display");
      try {
        window.katex.render(el.textContent, el, { displayMode: display, throwOnError: false });
      } catch (e) {
        el.title = String(e);
      }
    }
  }

  // Hover text: every element with data-h="n" shows entry n of the page's table.
  const table = JSON.parse(document.getElementById("hovers")?.textContent || "[]");
  const tip = document.createElement("div");
  tip.className = "tip";
  tip.hidden = true;
  document.body.appendChild(tip);
  const show = (el) => {
    const text = table[Number(el.dataset.h)];
    if (text === undefined) return;
    tip.textContent = text;
    tip.hidden = false;
    const r = el.getBoundingClientRect();
    const width = Math.min(640, document.documentElement.clientWidth - 16);
    tip.style.maxWidth = width + "px";
    let left = Math.max(8, Math.min(r.left, document.documentElement.clientWidth - width - 8));
    tip.style.left = left + window.scrollX + "px";
    tip.style.top = r.bottom + window.scrollY + 4 + "px";
  };
  const hide = () => { tip.hidden = true; };
  document.addEventListener("mouseover", (e) => {
    const el = e.target.closest?.("[data-h]");
    if (el) show(el); else hide();
  });
  document.addEventListener("focusin", (e) => {
    const el = e.target.closest?.("[data-h]");
    if (el) show(el); else hide();
  });
  window.addEventListener("scroll", hide, { passive: true });

  // The sidebar lists the headings of this page; mark the one being read, and keep
  // it in view in the sidebar, which scrolls separately from the page.
  const side = document.querySelector(".side");
  const subLinks = [...document.querySelectorAll(".side .sub a")];
  const targets = subLinks.map((a) => document.getElementById(decodeURIComponent(a.hash.slice(1))));
  let pending = false;
  const spy = () => {
    pending = false;
    const line = document.querySelector(".bar").offsetHeight + 16;
    let current = -1;
    targets.forEach((t, k) => { if (t && t.getBoundingClientRect().top <= line) current = k; });
    subLinks.forEach((a, k) => a.classList.toggle("current", k === current));
    const a = subLinks[current];
    if (a && side.scrollHeight > side.clientHeight) {
      const top = a.getBoundingClientRect().top - side.getBoundingClientRect().top + side.scrollTop;
      const bottom = top + a.offsetHeight;
      if (top < side.scrollTop + 40) side.scrollTop = top - 40;
      else if (bottom > side.scrollTop + side.clientHeight - 40)
        side.scrollTop = bottom - side.clientHeight + 40;
    }
  };
  if (subLinks.length) {
    window.addEventListener("scroll", () => {
      if (!pending) { pending = true; requestAnimationFrame(spy); }
    }, { passive: true });
    spy();
  }

  // Goal states: shown by default; the choice is remembered in this browser.
  const box = document.getElementById("show-goals");

  // Copy buttons. What is copied follows the goal-states checkbox.
  const codeText = (pre) => {
    const copy = pre.cloneNode(true);
    if (box && !box.checked) copy.querySelectorAll(".gs").forEach((g) => g.remove());
    return copy.textContent.replace(/\s+$/, "");
  };
  const copyButton = (label, title, text) => {
    const button = document.createElement("button");
    button.type = "button";
    button.className = "copy";
    button.textContent = label;
    button.title = title;
    button.addEventListener("click", async () => {
      const ok = await toClipboard(text());
      button.textContent = ok ? "Copied" : "Copy failed";
      setTimeout(() => { button.textContent = label; }, 1500);
    });
    return button;
  };
  const toClipboard = async (text) => {
    try {
      await navigator.clipboard.writeText(text);
      return true;
    } catch (e) {
      // older browsers, and pages not served over https or from localhost
      const area = document.createElement("textarea");
      area.value = text;
      area.setAttribute("readonly", "");
      area.style.position = "fixed";
      area.style.opacity = "0";
      document.body.appendChild(area);
      area.select();
      let ok = false;
      try { ok = document.execCommand("copy"); } catch (e2) {}
      area.remove();
      return ok;
    }
  };
  const pres = [...document.querySelectorAll("main pre.lean")];
  for (const pre of pres) {
    const wrap = document.createElement("div");
    wrap.className = "code";
    pre.replaceWith(wrap);
    wrap.append(pre, copyButton("Copy", "Copy this code (with goal states if they are shown)",
                                () => codeText(pre)));
  }
  // The whole page as Markdown, for pasting into a conversation with an LLM: the prose
  // as written in the source, and the code as shown.
  const plain = document.getElementById("plain");
  const h1 = document.querySelector("main h1");
  if (plain && h1) {
    const items = JSON.parse(plain.textContent);
    const markdown = () => {
      let n = 0;
      return items.map((item) => item === null
        ? "```lean\n" + codeText(pres[n++]) + "\n```"
        : item).join("\n\n") + "\n";
    };
    const p = document.createElement("p");
    p.className = "copy-page";
    p.append(copyButton("Copy page as Markdown",
      "The whole page as plain Markdown (with goal states if they are shown), "
      + "to paste into a conversation with an LLM", markdown));
    h1.after(p);
  }
  // Chapter maps: pointing at a box highlights what it calls and what calls it. Box
  // `nK` is the source of the edges with class `fK` and the target of those with `tK`.
  for (const map of document.querySelectorAll(".map")) {
    const clear = () => {
      map.classList.remove("focus");
      for (const el of map.querySelectorAll(".on, .near, .calls, .called"))
        el.classList.remove("on", "near", "calls", "called");
    };
    const focus = (node) => {
      clear();
      map.classList.add("focus");
      node.classList.add("on");
      const k = node.id.slice(1);
      for (const e of map.querySelectorAll(`.edge.f${k}, .edge.t${k}`)) {
        const out = e.classList.contains(`f${k}`);  // an arrow from this box: a caller
        e.classList.add(out ? "called" : "calls");
        const other = [...e.classList].find((c) => c[0] === (out ? "t" : "f") && /^\w\d+$/.test(c));
        map.querySelector(`#n${other.slice(1)}`)?.classList.add("near");
      }
    };
    map.addEventListener("mouseover", (e) => {
      const node = e.target.closest("g.node");
      if (node) focus(node); else clear();
    });
    map.addEventListener("focusin", (e) => {
      const node = e.target.closest("g.node");
      if (node) focus(node);
    });
    map.addEventListener("mouseleave", clear);
  }
  const shortcuts = document.getElementById("hide-shortcuts");
  if (shortcuts) {
    const hide = () => {
      for (const map of document.querySelectorAll(".map"))
        map.classList.toggle("no-shortcuts", shortcuts.checked);
    };
    try { shortcuts.checked = localStorage.getItem("nancago.shortcuts") === "hidden"; } catch (e) {}
    hide();
    shortcuts.addEventListener("change", () => {
      hide();
      try { localStorage.setItem("nancago.shortcuts", shortcuts.checked ? "hidden" : "shown"); }
      catch (e) {}
    });
  }

  if (box) {
    const apply = () => document.body.classList.toggle("hide-goals", !box.checked);
    try { box.checked = localStorage.getItem("nancago.goals") !== "hidden"; } catch (e) {}
    apply();
    box.addEventListener("change", () => {
      apply();
      try { localStorage.setItem("nancago.goals", box.checked ? "shown" : "hidden"); } catch (e) {}
    });
  }
});

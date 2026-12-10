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

  // Goal states: shown by default; the choice is remembered in this browser.
  const box = document.getElementById("show-goals");
  const apply = () => document.body.classList.toggle("hide-goals", !box.checked);
  try { box.checked = localStorage.getItem("nancago.goals") !== "hidden"; } catch (e) {}
  apply();
  box.addEventListener("change", () => {
    apply();
    try { localStorage.setItem("nancago.goals", box.checked ? "shown" : "hidden"); } catch (e) {}
  });
});

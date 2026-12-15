"""FastAPI server and VeriForge Studio interactive web dashboard."""

from __future__ import annotations

from typing import Any

import z3
from fastapi import FastAPI
from fastapi.responses import HTMLResponse
from pydantic import BaseModel, Field

from veriforge.benchmarks import BENCHMARKS
from veriforge.engine import ProofEngine
from veriforge.symbolic import verify_source

app = FastAPI(
    title="VeriForge Neuro-Symbolic Verification Studio",
    version="0.1.0",
)


class VerifyRequest(BaseModel):
    source: str
    function_name: str | None = None
    requires: list[str] | None = None
    ensures: list[str] | None = None


class RepairRequest(BaseModel):
    source: str
    function_name: str | None = None
    requires: list[str] | None = None
    ensures: list[str] | None = None
    description: str = ""
    max_rounds: int = Field(default=6, ge=1, le=12)
    enable_llm: bool = False


@app.get("/api/health")
def health() -> dict[str, Any]:
    return {"status": "ok", "z3_version": z3.get_version_string(), "benchmarks": len(BENCHMARKS)}


@app.get("/api/benchmarks")
def list_benchmarks() -> list[dict[str, str]]:
    return [
        {
            "id": bm.id,
            "title": bm.title,
            "category": bm.category,
            "tagline": bm.tagline,
            "source": bm.source,
        }
        for bm in BENCHMARKS.values()
    ]


@app.post("/api/verify")
def api_verify(req: VerifyRequest) -> dict[str, Any]:
    report = verify_source(
        req.source,
        requires=req.requires,
        ensures=req.ensures,
        function_name=req.function_name,
    )
    return report.to_dict()


@app.post("/api/repair")
def api_repair(req: RepairRequest) -> dict[str, Any]:
    engine = ProofEngine(max_rounds=req.max_rounds, enable_llm=req.enable_llm)
    session = engine.verify_and_repair(
        req.source,
        requires=req.requires,
        ensures=req.ensures,
        function_name=req.function_name,
        description=req.description,
    )
    return session.to_dict()


STUDIO_HTML = """<!DOCTYPE html>
<html lang="en">
<head>
<meta charset="utf-8" />
<meta name="viewport" content="width=device-width, initial-scale=1" />
<title>VeriForge | Neuro-Symbolic Z3 Verification Studio</title>
<style>
  :root {
    --bg: #0b101b;
    --panel: #131b2e;
    --panel-alt: #0f1626;
    --border: #253352;
    --text: #e6edf7;
    --muted: #8ea0c0;
    --accent: #38bdf8;
    --green: #22c55e;
    --red: #ef4444;
    --amber: #f59e0b;
    --mono: ui-monospace, SFMono-Regular, Menlo, Monaco, Consolas, monospace;
    --sans: system-ui, -apple-system, Segoe UI, Roboto, sans-serif;
  }
  * { box-sizing: border-box; }
  body { margin: 0; font-family: var(--sans); background: var(--bg); color: var(--text); }
  header {
    padding: 16px 24px; border-bottom: 1px solid var(--border);
    display: flex; align-items: center; justify-content: space-between;
    background: linear-gradient(90deg, #0d1424, #142038);
  }
  .brand { font-size: 20px; font-weight: 700; letter-spacing: 0.3px; }
  .brand span { color: var(--accent); }
  .pill { font-size: 12px; padding: 4px 10px; border-radius: 999px; border: 1px solid var(--border); color: var(--muted); }
  .layout { display: grid; grid-template-columns: 310px 1fr 1fr; gap: 16px; padding: 16px 24px; min-height: calc(100vh - 65px); }
  @media (max-width: 1120px) { .layout { grid-template-columns: 1fr; } }
  .card { background: var(--panel); border: 1px solid var(--border); border-radius: 12px; padding: 16px; display: flex; flex-direction: column; gap: 12px; }
  .card h2 { margin: 0; font-size: 14px; text-transform: uppercase; letter-spacing: 0.8px; color: var(--muted); }
  .bm-item {
    padding: 10px 12px; border-radius: 8px; border: 1px solid var(--border);
    background: var(--panel-alt); cursor: pointer; transition: border-color .15s, transform .1s;
  }
  .bm-item:hover, .bm-item.active { border-color: var(--accent); transform: translateY(-1px); }
  .bm-cat { font-size: 11px; color: var(--accent); font-weight: 600; }
  .bm-title { font-size: 14px; font-weight: 600; margin: 3px 0; }
  .bm-tag { font-size: 12px; color: var(--muted); }
  textarea {
    width: 100%; flex: 1; min-height: 360px; background: #090d16; color: #dbeafe;
    border: 1px solid var(--border); border-radius: 8px; padding: 12px;
    font-family: var(--mono); font-size: 13px; line-height: 1.5; resize: vertical;
  }
  .actions { display: flex; gap: 10px; flex-wrap: wrap; }
  button {
    border: 0; border-radius: 8px; padding: 10px 16px; font-weight: 600; font-size: 13px;
    cursor: pointer; transition: opacity .15s;
  }
  button:hover { opacity: 0.9; }
  .btn-primary { background: var(--accent); color: #05131f; }
  .btn-secondary { background: #1e293b; color: var(--text); border: 1px solid var(--border); }
  .round-box { border: 1px solid var(--border); border-radius: 8px; padding: 12px; background: var(--panel-alt); }
  .round-head { display: flex; justify-content: space-between; align-items: center; margin-bottom: 8px; }
  .badge { font-size: 11px; font-weight: 700; padding: 3px 8px; border-radius: 6px; }
  .badge.PROVEN { background: rgba(34, 197, 94, 0.16); color: var(--green); border: 1px solid rgba(34, 197, 94, 0.4); }
  .badge.FAILED { background: rgba(239, 68, 68, 0.16); color: var(--red); border: 1px solid rgba(239, 68, 68, 0.4); }
  .badge.ERROR, .badge.UNKNOWN { background: rgba(245, 158, 11, 0.16); color: var(--amber); border: 1px solid rgba(245, 158, 11, 0.4); }
  pre { margin: 8px 0 0; background: #070b13; padding: 10px; border-radius: 6px; font-family: var(--mono); font-size: 12px; white-space: pre-wrap; word-break: break-word; overflow-x: auto; border: 1px solid #1b2740; }
  .cert { border: 1px solid rgba(34, 197, 94, 0.45); background: rgba(34, 197, 94, 0.06); border-radius: 10px; padding: 12px; }
  .muted { color: var(--muted); font-size: 12px; }
</style>
</head>
<body>
<header>
  <div class="brand">Veri<span>Forge</span> &middot; Neuro-Symbolic Proof Engine</div>
  <div class="pill" id="z3-pill">Z3 SMT Solver Ready</div>
</header>
<main class="layout">
  <section class="card">
    <h2>Scenarios</h2>
    <div id="benchmarks" style="display:flex;flex-direction:column;gap:8px;"></div>
  </section>
  <section class="card">
    <h2>Python + @contract Editor</h2>
    <textarea id="code"></textarea>
    <div class="actions">
      <button class="btn-secondary" onclick="runVerify()">Verify Only (Z3)</button>
      <button class="btn-primary" onclick="runRepair()">Auto-Repair Loop (Propose &rarr; Z3 &rarr; Fix)</button>
    </div>
  </section>
  <section class="card" style="overflow-y:auto; max-height: calc(100vh - 97px);">
    <h2>Proof Trace &amp; Counterexamples</h2>
    <div id="output" style="display:flex;flex-direction:column;gap:10px;">
      <div class="muted">Select a scenario or edit code, then click Verify or Auto-Repair.</div>
    </div>
  </section>
</main>
<script>
let benchmarks = [];
let activeId = null;

function esc(s) {
  return String(s).replace(/&/g, "&amp;").replace(/</g, "&lt;").replace(/>/g, "&gt;");
}

async function init() {
  const [hRes, bRes] = await Promise.all([fetch("/api/health"), fetch("/api/benchmarks")]);
  const h = await hRes.json();
  document.getElementById("z3-pill").textContent = "Z3 v" + h.z3_version + " UNSAT Engine";
  benchmarks = await bRes.json();
  renderBenchmarks();
  if (benchmarks.length) selectBenchmark(benchmarks[0].id);
}

function renderBenchmarks() {
  const root = document.getElementById("benchmarks");
  root.innerHTML = benchmarks.map(b => `
    <div class="bm-item ${b.id === activeId ? "active" : ""}" onclick="selectBenchmark('${b.id}')">
      <div class="bm-cat">${esc(b.category)}</div>
      <div class="bm-title">${esc(b.title)}</div>
      <div class="bm-tag">${esc(b.tagline)}</div>
    </div>
  `).join("");
}

function selectBenchmark(id) {
  activeId = id;
  const bm = benchmarks.find(b => b.id === id);
  if (bm) document.getElementById("code").value = bm.source;
  renderBenchmarks();
}

async function runVerify() {
  const out = document.getElementById("output");
  out.innerHTML = "<div class='muted'>Running Z3 symbolic execution...</div>";
  const res = await fetch("/api/verify", {
    method: "POST",
    headers: {"Content-Type": "application/json"},
    body: JSON.stringify({source: document.getElementById("code").value})
  });
  const rep = await res.json();
  out.innerHTML = renderReport(rep, "Single-Pass Z3 Verification");
}

async function runRepair() {
  const out = document.getElementById("output");
  out.innerHTML = "<div class='muted'>Running Propose &rarr; Z3 &rarr; Counterexample &rarr; Auto-Repair loop...</div>";
  const res = await fetch("/api/repair", {
    method: "POST",
    headers: {"Content-Type": "application/json"},
    body: JSON.stringify({source: document.getElementById("code").value})
  });
  const sess = await res.json();
  let html = sess.rounds.map(r => {
    const repairNote = r.applied_strategy
      ? `<div class="muted" style="color:var(--accent);margin-bottom:6px;">Repair [${esc(r.applied_strategy)}]: ${esc(r.applied_explanation)}</div>`
      : "";
    return `<div class="round-box">
      <div class="round-head">
        <strong>Round ${r.round_number} <span class="muted">(${r.elapsed_ms} ms)</span></strong>
        <span class="badge ${r.report.status}">${r.report.status}</span>
      </div>
      ${repairNote}
      ${renderReportBody(r.report)}
    </div>`;
  }).join("");

  if (sess.certificate) {
    const c = sess.certificate;
    html += `<div class="cert">
      <div style="display:flex;justify-content:space-between;align-items:center;">
        <strong style="color:var(--green);">Proof Certificate: ${esc(c.certificate_id)}</strong>
        <span class="muted">${c.paths_proven} paths / ${c.obligations_proven} obligations</span>
      </div>
      <div class="muted" style="margin-top:4px;">SHA-256: <code>${esc(c.source_sha256)}</code></div>
      <pre>${esc(sess.final_source)}</pre>
    </div>`;
  }
  out.innerHTML = html;
}

function renderReport(rep, title) {
  return `<div class="round-box">
    <div class="round-head"><strong>${esc(title)}</strong><span class="badge ${rep.status}">${rep.status}</span></div>
    ${renderReportBody(rep)}
  </div>`;
}

function renderReportBody(rep) {
  let body = `<div class="muted">Function: <code>${esc(rep.function_name)}</code> &middot; Paths: ${rep.paths_explored} &middot; Obligations: ${rep.obligations_checked}</div>`;
  if (rep.counterexample) {
    const cx = rep.counterexample;
    body += `<pre style="border-color:rgba(239,68,68,0.4);color:#fecaca;">Counterexample (${esc(cx.kind)}): ${esc(cx.spec)}
Inputs: ${esc(JSON.stringify(cx.inputs))}
Actual Result: ${esc(JSON.stringify(cx.actual_result))}</pre>`;
  }
  if (rep.notes && rep.notes.length) {
    body += `<div class="muted" style="color:var(--amber);margin-top:6px;">${rep.notes.map(esc).join("<br/>")}</div>`;
  }
  return body;
}

init();
</script>
</body>
</html>
"""


@app.get("/", response_class=HTMLResponse)
def studio_index() -> str:
    return STUDIO_HTML

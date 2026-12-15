"""Integration tests for VeriForge FastAPI endpoints and Web Studio UI."""

from __future__ import annotations

from fastapi.testclient import TestClient

from veriforge.benchmarks import BENCHMARKS
from veriforge.server import app

client = TestClient(app)


def test_health_and_benchmarks_endpoints() -> None:
    h = client.get("/api/health")
    assert h.status_code == 200
    h_json = h.json()
    assert h_json["status"] == "ok"
    assert h_json["benchmarks"] == len(BENCHMARKS)

    b = client.get("/api/benchmarks")
    assert b.status_code == 200
    items = b.json()
    assert len(items) == len(BENCHMARKS)
    assert any(item["id"] == "zero_trust_mcp_guard" for item in items)


def test_studio_html_served() -> None:
    res = client.get("/")
    assert res.status_code == 200
    assert "VeriForge" in res.text
    assert "/api/repair" in res.text


def test_verify_and_repair_endpoints() -> None:
    buggy = BENCHMARKS["zero_trust_mcp_guard"].source
    v_res = client.post("/api/verify", json={"source": buggy})
    assert v_res.status_code == 200
    v_json = v_res.json()
    assert v_json["status"] == "FAILED"
    assert v_json["counterexample"]["inputs"]["trust_level"] == "untrusted"

    r_res = client.post("/api/repair", json={"source": buggy})
    assert r_res.status_code == 200
    r_json = r_res.json()
    assert r_json["proven"] is True
    assert r_json["certificate"]["certificate_id"].startswith("VF-")
    assert len(r_json["rounds"]) == 3

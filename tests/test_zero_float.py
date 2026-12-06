"""Pytest suite including strict AST zero-float audit for verify_zero_float.py."""

from __future__ import annotations

import ast
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
SRC = ROOT / "src"
if str(SRC) not in sys.path:
    sys.path.insert(0, str(SRC))

import verify_zero_float as vzf  # noqa: E402


FORBIDDEN_IMPORTS = {"numpy", "scipy", "math", "cmath", "decimal", "cvxpy", "mpmath"}
FORBIDDEN_CALLS = {"float", "evalf"}


def test_ast_zero_float_audit() -> None:
    """Strictly forbid floating-point literals, float() casts, evalf(), and numeric imports."""
    target = SRC / "verify_zero_float.py"
    source = target.read_text(encoding="utf-8")
    tree = ast.parse(source, filename=str(target))

    violations: list[str] = []
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, float):
            violations.append(f"Line {node.lineno}: float literal {node.value!r}")
        elif isinstance(node, ast.Import):
            for alias in node.names:
                root_mod = alias.name.split(".")[0]
                if root_mod in FORBIDDEN_IMPORTS:
                    violations.append(f"Line {node.lineno}: forbidden import {alias.name}")
        elif isinstance(node, ast.ImportFrom):
            if node.module:
                root_mod = node.module.split(".")[0]
                if root_mod in FORBIDDEN_IMPORTS:
                    violations.append(f"Line {node.lineno}: forbidden from-import {node.module}")
        elif isinstance(node, ast.Call):
            if isinstance(node.func, ast.Name) and node.func.id in FORBIDDEN_CALLS:
                violations.append(f"Line {node.lineno}: forbidden call {node.func.id}()")
            elif isinstance(node.func, ast.Attribute) and node.func.attr in FORBIDDEN_CALLS:
                violations.append(f"Line {node.lineno}: forbidden method .{node.func.attr}()")

    assert not violations, "Zero-float AST violations found:\n" + "\n".join(violations)


def test_jacobi_and_lemma41() -> None:
    res = vzf.verify_jacobi_and_second_order_algebra()
    assert res["jacobi_ad_verified"] is True
    assert res["lemma41_pure_state_witness_verified"] is True


def test_universality_and_schur_horn() -> None:
    res = vzf.verify_universality_and_schur_horn()
    assert res["two_kick_flat"] is True
    assert res["three_kick_universal"] is True
    assert res["four_kick_universal"] is True
    assert res["schur_horn_3x3_verified"] is True


def test_qubit_action_laws() -> None:
    res = vzf.verify_qubit_action_laws()
    assert res["pauli_cross_identity_verified"] is True
    assert res["triangle_l2_sos_verified"] is True
    assert len(res["regular_polygons_exact"]) == 6


def test_section9_architecture_all_24_permutations() -> None:
    res = vzf.verify_section9_architecture()
    assert res["stokes_pairs_verified"] == 576
    assert res["half_gram_gap"] == 4
    assert res["primitive_fixed_dim"] == 1
    assert res["gkls_restriction_exact"] is True
    assert res["diamond_coeff_fwd_rev"] == 8

# Operational Curvature of the Heisenberg Cut (v2)

Canonical AIRR.SCIENCE record: **[ARR-2026-0FF03PQCTD89KBTM](https://airr.science/papers/ARR-2026-0FF03PQCTD89KBTM/)**

Author: **Lluis Eriksson** (Independent Researcher, Östersund, Sweden — `editor@airr.science`)

## Summary

This repository contains the complete reproducible manuscript, standalone zero-Mathlib **Lean 4.36.0** formalization, AST-audited **zero-float SymPy** exact verifier, and separated **deterministic numerical campaign** for Version 2 of *Operational Curvature of the Heisenberg Cut: Exact Diamond Readout, a Discrete Stokes Law, and Sharp Action Bounds for Dissipative Zeno Holonomy*.

## Repository Structure

- `paper/paper.tex`, `paper/references.bib`, `paper/paper.pdf` — Version 2 LaTeX manuscript, bibliography, and stamped canonical PDF.
- `lean/OperationalCurvature.lean`, `lean/AuditAxioms.lean` — Standalone zero-Mathlib Lean 4.36.0 formalization (30 audited declarations, `0 sorry`, `0 warnings`, `0 native_decide`, `0 custom axioms`).
- `src/verify_zero_float.py` — AST-audited zero-float exact SymPy verifier (certifying Jacobi adjoint identity, Lemma 4.1 pure-state witness, Schur–Horn 3×3 construction, exact regular $m$-gon saturation for $m \in \{3,4,5,6,8,12\}$, all $24 \times 24 = 576$ permutation pairs of Section 9, exact GKLS restriction, and exact half-Gram characteristic polynomial $\lambda(\lambda-4)^6(\lambda-8)$).
- `tests/test_zero_float.py` — `pytest -W error` suite including strict AST zero-float enforcement.
- `src/numerical_campaign.py` — Separated deterministic numerical verification (seed `20260810`), certified primal–dual diamond-norm brackets, $O(\tau^3)$ Stokes scaling, $O(n^{-1/2})$ diffusive Zeno convergence, 2,000 random 3D closed loops, and vector PDF figure generation.
- `figures/fig1_stokes_and_zeno.pdf`, `figures/fig2_polygonal_action_law.pdf` — Vector PDF figures included in the manuscript.
- `data/exact_certificates.json`, `data/numerical_campaign.json` — Machine-readable exact and numerical verification outputs.

## Reproducing All Checks

```bash
# 1. Lean 4.36.0 formalization and axiom audit (zero Mathlib)
cd lean
lean -DwarningAsError=true -o OperationalCurvature.olean OperationalCurvature.lean
LEAN_PATH=. lean -DwarningAsError=true AuditAxioms.lean

# 2. AST-audited zero-float exact SymPy verification
cd ..
pytest -W error -v
python src/verify_zero_float.py

# 3. Separated deterministic numerical campaign and figures
python src/numerical_campaign.py
```

## Licenses

- Code (`lean/`, `src/`, `tests/`): **MIT** (`LICENSE`)
- Manuscript (`paper/`): **CC-BY-4.0**
- Data and metadata (`data/`, `CITATION.cff`, `LICENSES.json`): **CC0-1.0**

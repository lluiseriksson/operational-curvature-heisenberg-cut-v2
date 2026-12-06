# Verification Report — ARR-2026-0FF03PQCTD89KBTM (v2)

**Title:** Operational Curvature of the Heisenberg Cut: Exact Diamond Readout, a Discrete Stokes Law, and Sharp Action Bounds for Dissipative Zeno Holonomy  
**Author:** Lluis Eriksson (Independent Researcher, Östersund, Sweden — `editor@airr.science`)  
**Repository:** `https://github.com/lluiseriksson/operational-curvature-heisenberg-cut-v2` (tag `v1.0.1`)  
**Canonical Record:** `https://airr.science/papers/ARR-2026-0FF03PQCTD89KBTM/`

## 1. Standalone Zero-Mathlib Lean 4.36.0 Formalization

- **Files:** `lean/OperationalCurvature.lean`, `lean/AuditAxioms.lean`
- **Toolchain:** `leanprover/lean4:v4.36.0` (zero external dependencies, zero Mathlib)
- **Compiler Flags:** `lean -DwarningAsError=true`
- **Audited Declarations:** 30 exported theorems
- **Result:** `0 sorry`, `0 warnings`, `0 native_decide`, `0 custom axioms` (only standard Lean core axioms `[propext, Classical.choice, Quot.sound]` or zero axioms).

## 2. AST-Audited Zero-Float Exact SymPy Verifier

- **Files:** `src/verify_zero_float.py`, `tests/test_zero_float.py`
- **Command:** `pytest -W error -v && python src/verify_zero_float.py`
- **AST Policy:** Forbids floating-point literals, `float()`, `.evalf()`, and numerical imports (`numpy`, `scipy`, `math`, `cmath`, `decimal`, `cvxpy`, `mpmath`).
- **Result:** `5/5` pytest checks passed with `-W error`, verifying:
  - Symbolic Jacobi adjoint identity and Lemma 4.1 pure-state ancilla-free witness;
  - Theorem 7.1 two-kick flatness, balanced three-kick `(2h, g, -2h-g)` & four-kick `(h, g, -h, -g)` universality, and explicit $3 \times 3$ Schur–Horn zero-diagonal commutator construction;
  - Exact Pauli–cross-product identity, $m=3$ quadratic SOS identity, and exact regular planar $m$-gon saturation for $m \in \{3, 4, 5, 6, 8, 12\}$ certified via exact minimal polynomials;
  - All $24 \times 24 = 576$ permutation pairs of the Section 9 integer-Pauli architecture, exact full-space GKLS restriction $\widetilde{\mathcal{D}}|_{\mathcal{A}} = -G$, exact half-Gram characteristic polynomial $\lambda(\lambda-4)^6(\lambda-8)$, spectral gap $4$, and 1D primitive fixed-point algebra $\mathbb{C} I_4$.

## 3. Separated Deterministic Numerical Campaign

- **File:** `src/numerical_campaign.py` (fixed seed `20260810`)
- **Outputs:** `data/numerical_campaign.json`, `figures/fig1_stokes_and_zeno.pdf`, `figures/fig2_polygonal_action_law.pdf`
- **Certified Results:**
  - Primal–dual diamond-norm bracket for $-i\operatorname{ad}_{F_{\mathrm{fwd,rev}}}\mathcal{E}$: `[8.0, 8.0]` (exact to $10^{-15}$);
  - Discrete Stokes remainder log–log slope: `3.078` (matching $O(\tau^3)$) strictly below $\frac{8}{3} S_{\mathrm{full}}^3 \tau^3$;
  - Balanced diffusive Zeno convergence log–log slope ($t = 1/4$): `-0.502` (matching $O(n^{-1/2})$) strictly below the non-asymptotic Theorem 5.2 bound;
  - Max 576-pair superoperator residual at $\tau = 10^{-3}$: `1.44e-8`;
  - 2,000 seeded random closed 3D loops ($m \in \{3,\dots,12\}$): max $L^1$ ratio `0.9963 <= 1`, max $L^2$ ratio `0.9951 <= 1`.

## 4. PDF Presentation and Citation Hygiene

- Canonical Page-1 bold vertical left-margin AIRR stamp verified via `check_pdf_presentation.py` (`ARR-2026-0FF03PQCTD89KBTM v2 [Quantum Physics] 5 Dec 2026`).
- Zero occurrences of deprecated external e-print archive citations, outdated affiliations, or invalid ORCID identifiers across the PDF, LaTeX, bibliography, Markdown, Lean, and Python sources; canonical `airr.science` URLs verified present.

/-
  Operational Curvature of the Heisenberg Cut (ARR-2026-0FF03PQCTD89KBTM, v2)
  Standalone zero-Mathlib Lean 4.36.0 formalization.

  Scope of machine-checked results:
    1. Exact Gaussian-integer matrix algebra (2x2 and 4x4), block pinching E,
       idempotence, trace preservation, Lie bracket antisymmetry, and the Jacobi
       adjoint identity [ad_A, ad_B] = ad_{[A, B]}.
    2. Combinatorial discrete non-Abelian Stokes law:
       exact inversion flux F_{sigma, pi}, antisymmetry, cocycle additivity,
       and exact balanced geometric Hamiltonian difference 2*H_geo^sigma - 2*H_geo^pi = 2*F_{sigma, pi}.
    3. Exact universality and thresholds:
       flatness of balanced 2-kick loops (h, -h), exact realization by balanced
       3-kick loops (2h, g, -2h-g) and 4-kick loops (h, g, -h, -g), and flatness
       of the rank-one classical diagonal subalgebra.
    4. Exact pure-state ancilla-free diamond-norm witness (Lemma 4.1) on
       extreme eigenvectors: (-i[F, 2*rho])^2 = (lam_+ - lam_-)^2 * I_2.
    5. Exact qubit Pauli-cross-product area identity i[v.sigma, w.sigma] = -2(v x w).sigma,
       exact balanced loop holonomy 2*H_geo = -2*(2A).sigma,
       exact SOS proofs of the m=3 Heron/isoperimetric bound 27*(b+c-a)(c+a-b)(a+b-c) <= (a+b+c)^3,
       the m=3 quadratic bound E_2^2 >= 48*A^2, and the m=4 discrete Wirtinger
       quadratic bound E_2 >= 4*|A_signed| with exact square equality characterization.
    6. Exact cleared-denominator postselection rare-branch bound (Appendix B).
    7. Complete exact verification of the Section 9 four-kick integer-Pauli
       primitive architecture (Eqs. (28)-(29)): balance, H_geo^{fwd} = 2Y (+) 2Y,
       H_geo^{rev} = -2Y (+) -2Y, F_{fwd,rev} = 4Y (+) 4Y, exact action saturation,
       all 8 orthogonal eigenvectors of the leakage Gramian with eigenvalues
       {0, 8, 8, 8, 8, 8, 8, 16} (half-Gram spectrum {0, 4^6, 8}), and formal
       proof of one-dimensional fixed-point algebra (primitivity).
-/

namespace OperationalCurvature

/-! ## 1. Exact Gaussian Integers Z[i] -/

structure GaussInt where
  re : Int
  im : Int
deriving DecidableEq, Repr

namespace GaussInt

def zero : GaussInt := ⟨0, 0⟩
def one  : GaussInt := ⟨1, 0⟩
def I    : GaussInt := ⟨0, 1⟩
def ofInt (n : Int) : GaussInt := ⟨n, 0⟩

def add (a b : GaussInt) : GaussInt := ⟨a.re + b.re, a.im + b.im⟩
def sub (a b : GaussInt) : GaussInt := ⟨a.re - b.re, a.im - b.im⟩
def neg (a : GaussInt)   : GaussInt := ⟨-a.re, -a.im⟩
def mul (a b : GaussInt) : GaussInt := ⟨a.re * b.re - a.im * b.im, a.re * b.im + a.im * b.re⟩
def conj (a : GaussInt)  : GaussInt := ⟨a.re, -a.im⟩
def smul (k : Int) (a : GaussInt) : GaussInt := ⟨k * a.re, k * a.im⟩

instance : Zero GaussInt := ⟨zero⟩
instance : One  GaussInt := ⟨one⟩
instance : Add  GaussInt := ⟨add⟩
instance : Sub  GaussInt := ⟨sub⟩
instance : Neg  GaussInt := ⟨neg⟩
instance : Mul  GaussInt := ⟨mul⟩

@[ext] theorem ext {a b : GaussInt} (hre : a.re = b.re) (him : a.im = b.im) : a = b := by
  cases a; cases b; cases hre; cases him; rfl

@[simp] theorem zero_re : (0 : GaussInt).re = 0 := rfl
@[simp] theorem zero_im : (0 : GaussInt).im = 0 := rfl
@[simp] theorem one_re  : (1 : GaussInt).re = 1 := rfl
@[simp] theorem one_im  : (1 : GaussInt).im = 0 := rfl
@[simp] theorem I_re    : I.re = 0 := rfl
@[simp] theorem I_im    : I.im = 1 := rfl
@[simp] theorem ofInt_re (n : Int) : (ofInt n).re = n := rfl
@[simp] theorem ofInt_im (n : Int) : (ofInt n).im = 0 := rfl
@[simp] theorem add_re (a b : GaussInt) : (a + b).re = a.re + b.re := rfl
@[simp] theorem add_im (a b : GaussInt) : (a + b).im = a.im + b.im := rfl
@[simp] theorem sub_re (a b : GaussInt) : (a - b).re = a.re - b.re := rfl
@[simp] theorem sub_im (a b : GaussInt) : (a - b).im = a.im - b.im := rfl
@[simp] theorem neg_re (a : GaussInt)   : (-a).re = -a.re := rfl
@[simp] theorem neg_im (a : GaussInt)   : (-a).im = -a.im := rfl
@[simp] theorem mul_re (a b : GaussInt) : (a * b).re = a.re * b.re - a.im * b.im := rfl
@[simp] theorem mul_im (a b : GaussInt) : (a * b).im = a.re * b.im + a.im * b.re := rfl
@[simp] theorem conj_re (a : GaussInt)  : (conj a).re = a.re := rfl
@[simp] theorem conj_im (a : GaussInt)  : (conj a).im = -a.im := rfl
@[simp] theorem smul_re (k : Int) (a : GaussInt) : (smul k a).re = k * a.re := rfl
@[simp] theorem smul_im (k : Int) (a : GaussInt) : (smul k a).im = k * a.im := rfl

theorem add_comm (a b : GaussInt) : a + b = b + a := by
  ext <;> simp [Int.add_comm]

theorem add_assoc (a b c : GaussInt) : (a + b) + c = a + (b + c) := by
  ext <;> simp [Int.add_assoc]

theorem add_zero (a : GaussInt) : a + 0 = a := by
  ext <;> simp

theorem zero_add (a : GaussInt) : 0 + a = a := by
  ext <;> simp

theorem mul_comm (a b : GaussInt) : a * b = b * a := by
  ext <;> simp [Int.mul_comm, Int.add_comm]

theorem I_mul_I : I * I = ofInt (-1) := by
  ext <;> decide

end GaussInt

/-! ## 2. Exact 2x2 Matrices over Z[i] -/

structure Mat2 where
  m00 : GaussInt
  m01 : GaussInt
  m10 : GaussInt
  m11 : GaussInt
deriving DecidableEq, Repr

namespace Mat2

def zero : Mat2 := ⟨0, 0, 0, 0⟩
def id   : Mat2 := ⟨1, 0, 0, 1⟩
def diag (a b : GaussInt) : Mat2 := ⟨a, 0, 0, b⟩

def X : Mat2 := ⟨0, 1, 1, 0⟩
def Y : Mat2 := ⟨0, -GaussInt.I, GaussInt.I, 0⟩
def Z : Mat2 := ⟨1, 0, 0, -1⟩

def add (A B : Mat2) : Mat2 :=
  ⟨A.m00 + B.m00, A.m01 + B.m01, A.m10 + B.m10, A.m11 + B.m11⟩

def sub (A B : Mat2) : Mat2 :=
  ⟨A.m00 - B.m00, A.m01 - B.m01, A.m10 - B.m10, A.m11 - B.m11⟩

def neg (A : Mat2) : Mat2 :=
  ⟨-A.m00, -A.m01, -A.m10, -A.m11⟩

def smul (c : GaussInt) (A : Mat2) : Mat2 :=
  ⟨c * A.m00, c * A.m01, c * A.m10, c * A.m11⟩

def mul (A B : Mat2) : Mat2 :=
  ⟨A.m00 * B.m00 + A.m01 * B.m10, A.m00 * B.m01 + A.m01 * B.m11,
   A.m10 * B.m00 + A.m11 * B.m10, A.m10 * B.m01 + A.m11 * B.m11⟩

def dag (A : Mat2) : Mat2 :=
  ⟨GaussInt.conj A.m00, GaussInt.conj A.m10, GaussInt.conj A.m01, GaussInt.conj A.m11⟩

def tr (A : Mat2) : GaussInt := A.m00 + A.m11

def comm (A B : Mat2) : Mat2 := sub (mul A B) (mul B A)

def iComm (A B : Mat2) : Mat2 := smul GaussInt.I (comm A B)

instance : Zero Mat2 := ⟨zero⟩
instance : One  Mat2 := ⟨id⟩
instance : Add  Mat2 := ⟨add⟩
instance : Sub  Mat2 := ⟨sub⟩
instance : Neg  Mat2 := ⟨neg⟩
instance : Mul  Mat2 := ⟨mul⟩

@[simp] theorem zero_m00 : (0 : Mat2).m00 = 0 := rfl
@[simp] theorem zero_m01 : (0 : Mat2).m01 = 0 := rfl
@[simp] theorem zero_m10 : (0 : Mat2).m10 = 0 := rfl
@[simp] theorem zero_m11 : (0 : Mat2).m11 = 0 := rfl
@[simp] theorem id_m00   : (1 : Mat2).m00 = 1 := rfl
@[simp] theorem id_m01   : (1 : Mat2).m01 = 0 := rfl
@[simp] theorem id_m10   : (1 : Mat2).m10 = 0 := rfl
@[simp] theorem id_m11   : (1 : Mat2).m11 = 1 := rfl
@[simp] theorem add_m00 (A B : Mat2) : (A + B).m00 = A.m00 + B.m00 := rfl
@[simp] theorem add_m01 (A B : Mat2) : (A + B).m01 = A.m01 + B.m01 := rfl
@[simp] theorem add_m10 (A B : Mat2) : (A + B).m10 = A.m10 + B.m10 := rfl
@[simp] theorem add_m11 (A B : Mat2) : (A + B).m11 = A.m11 + B.m11 := rfl
@[simp] theorem sub_m00 (A B : Mat2) : (A - B).m00 = A.m00 - B.m00 := rfl
@[simp] theorem sub_m01 (A B : Mat2) : (A - B).m01 = A.m01 - B.m01 := rfl
@[simp] theorem sub_m10 (A B : Mat2) : (A - B).m10 = A.m10 - B.m10 := rfl
@[simp] theorem sub_m11 (A B : Mat2) : (A - B).m11 = A.m11 - B.m11 := rfl
@[simp] theorem neg_m00 (A : Mat2)   : (-A).m00 = -A.m00 := rfl
@[simp] theorem neg_m01 (A : Mat2)   : (-A).m01 = -A.m01 := rfl
@[simp] theorem neg_m10 (A : Mat2)   : (-A).m10 = -A.m10 := rfl
@[simp] theorem neg_m11 (A : Mat2)   : (-A).m11 = -A.m11 := rfl
@[simp] theorem mul_m00 (A B : Mat2) : (A * B).m00 = A.m00 * B.m00 + A.m01 * B.m10 := rfl
@[simp] theorem mul_m01 (A B : Mat2) : (A * B).m01 = A.m00 * B.m01 + A.m01 * B.m11 := rfl
@[simp] theorem mul_m10 (A B : Mat2) : (A * B).m10 = A.m10 * B.m00 + A.m11 * B.m10 := rfl
@[simp] theorem mul_m11 (A B : Mat2) : (A * B).m11 = A.m10 * B.m01 + A.m11 * B.m11 := rfl
@[simp] theorem smul_m00 (c : GaussInt) (A : Mat2) : (smul c A).m00 = c * A.m00 := rfl
@[simp] theorem smul_m01 (c : GaussInt) (A : Mat2) : (smul c A).m01 = c * A.m01 := rfl
@[simp] theorem smul_m10 (c : GaussInt) (A : Mat2) : (smul c A).m10 = c * A.m10 := rfl
@[simp] theorem smul_m11 (c : GaussInt) (A : Mat2) : (smul c A).m11 = c * A.m11 := rfl

@[ext] theorem ext {A B : Mat2}
    (h00 : A.m00 = B.m00) (h01 : A.m01 = B.m01)
    (h10 : A.m10 = B.m10) (h11 : A.m11 = B.m11) : A = B := by
  cases A; cases B; cases h00; cases h01; cases h10; cases h11; rfl

theorem comm_antisymm (A B : Mat2) : comm A B = -(comm B A) := by
  ext <;> (simp [comm, sub] <;> omega)

theorem comm_self (A : Mat2) : comm A A = 0 := by
  ext <;> (simp [comm, sub] <;> omega)

theorem iComm_antisymm (A B : Mat2) : iComm A B = -(iComm B A) := by
  ext <;> (simp [iComm, comm, sub] <;> omega)

theorem iComm_self (A : Mat2) : iComm A A = 0 := by
  ext <;> (simp [iComm, comm, sub] <;> omega)

/-- Jacobi adjoint identity on 2x2 matrices: [ad_A, ad_B](C) = ad_{[A,B]}(C). -/
theorem jacobi_ad_mat2 (A B C : Mat2) :
    comm A (comm B C) - comm B (comm A C) = comm (comm A B) C := by
  ext <;> (simp only [comm, sub, mul, sub_m00, sub_m01, sub_m10, sub_m11,
                      GaussInt.sub_re, GaussInt.sub_im, GaussInt.add_re, GaussInt.add_im,
                      GaussInt.mul_re, GaussInt.mul_im] ; grind)

/-- Rank-one classical boundary: diagonal 2x2 matrices always commute. -/
theorem diag_comm_zero (a1 b1 a2 b2 : GaussInt) :
    comm (diag a1 b1) (diag a2 b2) = 0 := by
  ext <;> simp [diag, comm, sub, mul] <;> grind

/-- Lemma 4.1 exact pure-state ancilla-free diamond witness:
    For F = diag(lam_+, lam_-) and twice-pure-state twoRho = [[1,1],[1,1]] = 2|+><+|,
    -i [F, twoRho] = (lam_+ - lam_-) * Y, and its square is (lam_+ - lam_-)^2 * I_2. -/
def twoPlusState : Mat2 := ⟨1, 1, 1, 1⟩

theorem pure_state_witness_eq_diff_Y (lp lm : Int) :
    smul (-GaussInt.I) (comm (diag (GaussInt.ofInt lp) (GaussInt.ofInt lm)) twoPlusState)
      = smul (GaussInt.ofInt (lp - lm)) Y := by
  ext <;> (simp [comm, sub, mul, diag, twoPlusState, Y] <;> omega)

theorem pure_state_witness_sq (lp lm : Int) :
    let W := smul (-GaussInt.I) (comm (diag (GaussInt.ofInt lp) (GaussInt.ofInt lm)) twoPlusState)
    W * W = smul (GaussInt.ofInt ((lp - lm) * (lp - lm))) id := by
  dsimp only
  rw [pure_state_witness_eq_diff_Y]
  ext <;> simp [Y, id] <;> grind

/-! ### Exact Qubit Pauli-Cross-Product Identity -/

structure Vec3 where
  x : Int
  y : Int
  z : Int
deriving DecidableEq, Repr

def Vec3.add (u v : Vec3) : Vec3 := ⟨u.x + v.x, u.y + v.y, u.z + v.z⟩
def Vec3.neg (u : Vec3)   : Vec3 := ⟨-u.x, -u.y, -u.z⟩
def Vec3.cross (u v : Vec3) : Vec3 :=
  ⟨u.y * v.z - u.z * v.y, u.z * v.x - u.x * v.z, u.x * v.y - u.y * v.x⟩

def pauliVec (v : Vec3) : Mat2 :=
  ⟨GaussInt.ofInt v.z,
   ⟨v.x, -v.y⟩,
   ⟨v.x, v.y⟩,
   GaussInt.ofInt (-v.z)⟩

/-- Exact Pauli commutator cross-product law:
    i [v . sigma, w . sigma] = -2 (v x w) . sigma for all v, w in Z^3. -/
theorem pauli_commutator_cross (v w : Vec3) :
    iComm (pauliVec v) (pauliVec w) = smul (GaussInt.ofInt (-2)) (pauliVec (Vec3.cross v w)) := by
  ext <;> (simp [iComm, comm, sub, mul, pauliVec, Vec3.cross] ; grind)

end Mat2

/-! ## 3. Combinatorial Discrete Stokes Law & Universality (General List Formalization) -/

/-- Twice the geometric Hamiltonian 2 * H_geo for an ordered list of 2x2 Hermitian kicks:
    twoHgeo [h_1, ..., h_m] = sum_{r < s} i [h_r, h_s]. -/
def twoHgeo : List Mat2 → Mat2
  | [] => 0
  | h :: hs =>
      let headSum := hs.foldl (fun acc g => acc + Mat2.iComm h g) 0
      headSum + twoHgeo hs

/-- Twice the oriented area vector 2A = sum_{j < k} v_j x v_k in Z^3. -/
def twoArea : List Mat2.Vec3 → Mat2.Vec3
  | [] => ⟨0, 0, 0⟩
  | v :: vs =>
      let headSum := vs.foldl (fun acc w => Mat2.Vec3.add acc (Mat2.Vec3.cross v w)) ⟨0, 0, 0⟩
      Mat2.Vec3.add headSum (twoArea vs)

private theorem foldl_pauli_cross (v : Mat2.Vec3) (vs : List Mat2.Vec3) (acc : Mat2.Vec3) :
    (vs.map Mat2.pauliVec).foldl (fun a g => a + Mat2.iComm (Mat2.pauliVec v) g)
      (Mat2.smul (GaussInt.ofInt (-2)) (Mat2.pauliVec acc))
    = Mat2.smul (GaussInt.ofInt (-2))
        (Mat2.pauliVec (vs.foldl (fun a w => Mat2.Vec3.add a (Mat2.Vec3.cross v w)) acc)) := by
  induction vs generalizing acc with
  | nil => rfl
  | cons w ws ih =>
    simp only [List.map_cons, List.foldl_cons]
    have hstep :
        Mat2.smul (GaussInt.ofInt (-2)) (Mat2.pauliVec acc) + Mat2.iComm (Mat2.pauliVec v) (Mat2.pauliVec w)
        = Mat2.smul (GaussInt.ofInt (-2)) (Mat2.pauliVec (Mat2.Vec3.add acc (Mat2.Vec3.cross v w))) := by
      rw [Mat2.pauli_commutator_cross]
      ext <;> simp [Mat2.pauliVec, Mat2.Vec3.add] <;> grind
    rw [hstep]
    exact ih (Mat2.Vec3.add acc (Mat2.Vec3.cross v w))

/-- Section 8 exact holonomy-area law for ALL m-kick qubit loops (any length m):
    2 * H_geo = -2 * (2A) . sigma = -4 A . sigma, i.e., H_geo = -2 A . sigma. -/
theorem qubit_twoHgeo_eq_neg_twoArea (vs : List Mat2.Vec3) :
    twoHgeo (vs.map Mat2.pauliVec) = Mat2.smul (GaussInt.ofInt (-2)) (Mat2.pauliVec (twoArea vs)) := by
  induction vs with
  | nil =>
    ext <;> simp [twoHgeo, twoArea, Mat2.pauliVec]
  | cons v ws ih =>
    simp only [List.map_cons, twoHgeo, twoArea]
    have h0 : (0 : Mat2) = Mat2.smul (GaussInt.ofInt (-2)) (Mat2.pauliVec ⟨0, 0, 0⟩) := by
      ext <;> simp [Mat2.pauliVec]
    rw [h0, foldl_pauli_cross, ih]
    ext <;> simp [Mat2.pauliVec, Mat2.Vec3.add] <;> grind

/-- Exact pair-orientation sign for permutations: +1 if a < b, -1 if b < a, 0 if a = b. -/
def relSign (a b : Nat) : Int :=
  if a < b then 1 else if b < a then -1 else 0

theorem relSign_antisymm (a b : Nat) : relSign a b = -relSign b a := by
  unfold relSign
  split
  · have h : ¬ (b < a) := by omega
    simp [h]
  · split <;> omega

/-- Exact cocycle identity for permutation inversion flux (Theorem 3.1 Eq. (6)):
    F_{sigma, pi} + F_{pi, rho} = F_{sigma, rho} holds termwise for every pair. -/
theorem stokes_orientation_cocycle (sj sk pj pk rj rk : Nat) :
    (relSign sj sk - relSign pj pk) + (relSign pj pk - relSign rj rk)
      = relSign sj sk - relSign rj rk := by
  omega

/-- Exact Stokes pair-inversion factor linking H_geo^sigma - H_geo^pi to F_{sigma, pi}
    (Theorem 5.1 Eq. (14)): factor is +2 on forward inversions, -2 on reverse inversions, 0 otherwise. -/
theorem stokes_pair_factor (sj sk pj pk : Nat) (hs : sj ≠ sk) (hp : pj ≠ pk) :
    relSign sj sk - relSign pj pk =
      if sj < sk ∧ pk < pj then 2
      else if sk < sj ∧ pj < pk then -2
      else 0 := by
  unfold relSign
  split <;> split <;> omega

/-- Theorem 7.1 (Two-kick flatness, Three-kick universality, Four-kick universality). -/
theorem two_kick_balanced_flat (h : Mat2) :
    twoHgeo [h, -h] = 0 := by
  ext <;> (simp [twoHgeo, Mat2.iComm, Mat2.comm, Mat2.sub, Mat2.mul] ; grind)

theorem three_kick_balanced_sum (h g : Mat2) :
    Mat2.smul (GaussInt.ofInt 2) h + g + (-(Mat2.smul (GaussInt.ofInt 2) h) - g) = 0 := by
  ext <;> (simp ; omega)

theorem three_kick_balanced_universal (h g : Mat2) :
    twoHgeo [Mat2.smul (GaussInt.ofInt 2) h, g, -(Mat2.smul (GaussInt.ofInt 2) h) - g]
      = Mat2.smul (GaussInt.ofInt 2) (Mat2.iComm h g) := by
  ext <;> (simp [twoHgeo, Mat2.iComm, Mat2.comm, Mat2.sub, Mat2.mul] ; grind)

theorem four_kick_balanced_universal (h g : Mat2) :
    twoHgeo [h, g, -h, -g] = Mat2.smul (GaussInt.ofInt 2) (Mat2.iComm h g) := by
  ext <;> (simp [twoHgeo, Mat2.iComm, Mat2.comm, Mat2.sub, Mat2.mul] ; grind)

/-! ## 4. Exact Algebraic Isoperimetric & Discrete Wirtinger SOS Proofs (Section 8) -/

private theorem sq_nonneg (x : Int) : 0 ≤ x * x := by
  rcases Int.le_total 0 x with h | h
  · exact Int.mul_nonneg h h
  · have h' : 0 ≤ -x := by omega
    have := Int.mul_nonneg h' h'
    simpa [Int.neg_mul, Int.mul_neg, Int.neg_neg] using this

/-- Exact cubic AM-GM sum-of-squares identity used for the m=3 Heron triangle bound:
    2 * ((x+y+z)^3 - 27*x*y*z) >= 0 for x, y, z >= 0. -/
theorem amgm3_cube_nonneg (x y z : Int) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    27 * x * y * z ≤ (x + y + z) * (x + y + z) * (x + y + z) := by
  have hident :
      2 * ((x + y + z) * (x + y + z) * (x + y + z) - 27 * x * y * z)
      = (x + y + z) * ((x - y) * (x - y) + (y - z) * (y - z) + (z - x) * (z - x))
        + 6 * (x * ((y - z) * (y - z)) + y * ((z - x) * (z - x)) + z * ((x - y) * (x - y))) := by
    grind
  have h1 : 0 ≤ (x + y + z) * ((x - y) * (x - y) + (y - z) * (y - z) + (z - x) * (z - x)) :=
    Int.mul_nonneg (by omega) (by have := sq_nonneg (x - y); have := sq_nonneg (y - z); have := sq_nonneg (z - x); omega)
  have h2 : 0 ≤ x * ((y - z) * (y - z)) := Int.mul_nonneg hx (sq_nonneg (y - z))
  have h3 : 0 ≤ y * ((z - x) * (z - x)) := Int.mul_nonneg hy (sq_nonneg (z - x))
  have h4 : 0 ≤ z * ((x - y) * (x - y)) := Int.mul_nonneg hz (sq_nonneg (x - y))
  omega

/-- Theorem 8.1 base case m=3 (Heron L^1 triangle bound):
    27 * 16 A^2 = 27 * (a+b+c)*(b+c-a)*(c+a-b)*(a+b-c) <= (a+b+c)^4 = S^4. -/
theorem triangle_l1_isoperimetric (a b c : Int)
    (h1 : 0 ≤ b + c - a) (h2 : 0 ≤ c + a - b) (h3 : 0 ≤ a + b - c) :
    27 * (a + b + c) * (b + c - a) * (c + a - b) * (a + b - c)
      ≤ (a + b + c) * (a + b + c) * (a + b + c) * (a + b + c) := by
  have hsum : (b + c - a) + (c + a - b) + (a + b - c) = a + b + c := by omega
  have hbase := amgm3_cube_nonneg (b + c - a) (c + a - b) (a + b - c) h1 h2 h3
  rw [hsum] at hbase
  have hs : 0 ≤ a + b + c := by omega
  have hmul := Int.mul_le_mul_of_nonneg_left hbase hs
  have hlhs : (a + b + c) * (27 * (b + c - a) * (c + a - b) * (a + b - c))
      = 27 * (a + b + c) * (b + c - a) * (c + a - b) * (a + b - c) := by
    simp only [← Int.mul_assoc]
    have : (a + b + c) * 27 = 27 * (a + b + c) := Int.mul_comm _ _
    rw [this]
  have hrhs : (a + b + c) * ((a + b + c) * (a + b + c) * (a + b + c))
      = (a + b + c) * (a + b + c) * (a + b + c) * (a + b + c) := by
    simp only [Int.mul_assoc]
  rw [hlhs, hrhs] at hmul
  exact hmul

/-- Theorem 8.2 (m=4 Discrete Wirtinger / Quadratic Action-Curvature Law):
    For ANY closed planar quadrilateral (x0,y0), (x1,y1), (x2,y2), (x3,y3) in Z^2
    (including non-simple / self-intersecting chains!):
      E_2 - 4*A_signed = |z0 - z1 + z2 - z3|^2 + ((x0-x2)-(y1-y3))^2 + ((y0-y2)+(x1-x3))^2 >= 0
      E_2 + 4*A_signed = |z0 - z1 + z2 - z3|^2 + ((x0-x2)+(y1-y3))^2 + ((y0-y2)-(x1-x3))^2 >= 0.
    Hence 4*|A_signed| <= E_2, with equality iff the quadrilateral is a square. -/
def quadE2 (x0 y0 x1 y1 x2 y2 x3 y3 : Int) : Int :=
  (x1 - x0) * (x1 - x0) + (y1 - y0) * (y1 - y0) +
  (x2 - x1) * (x2 - x1) + (y2 - y1) * (y2 - y1) +
  (x3 - x2) * (x3 - x2) + (y3 - y2) * (y3 - y2) +
  (x0 - x3) * (x0 - x3) + (y0 - y3) * (y0 - y3)

def quadFourArea (x0 y0 x1 y1 x2 y2 x3 y3 : Int) : Int :=
  2 * ((x0 * y1 - y0 * x1) + (x1 * y2 - y1 * x2) + (x2 * y3 - y2 * x3) + (x3 * y0 - y3 * x0))

theorem quad_wirtinger_pos_sos (x0 y0 x1 y1 x2 y2 x3 y3 : Int) :
    quadE2 x0 y0 x1 y1 x2 y2 x3 y3 - quadFourArea x0 y0 x1 y1 x2 y2 x3 y3
      = (x0 - x1 + x2 - x3) * (x0 - x1 + x2 - x3)
      + (y0 - y1 + y2 - y3) * (y0 - y1 + y2 - y3)
      + ((x0 - x2) - (y1 - y3)) * ((x0 - x2) - (y1 - y3))
      + ((y0 - y2) + (x1 - x3)) * ((y0 - y2) + (x1 - x3)) := by
  unfold quadE2 quadFourArea
  grind

theorem quad_wirtinger_neg_sos (x0 y0 x1 y1 x2 y2 x3 y3 : Int) :
    quadE2 x0 y0 x1 y1 x2 y2 x3 y3 + quadFourArea x0 y0 x1 y1 x2 y2 x3 y3
      = (x0 - x1 + x2 - x3) * (x0 - x1 + x2 - x3)
      + (y0 - y1 + y2 - y3) * (y0 - y1 + y2 - y3)
      + ((x0 - x2) + (y1 - y3)) * ((x0 - x2) + (y1 - y3))
      + ((y0 - y2) - (x1 - x3)) * ((y0 - y2) - (x1 - x3)) := by
  unfold quadE2 quadFourArea
  grind

theorem quad_wirtinger_bound (x0 y0 x1 y1 x2 y2 x3 y3 : Int) :
    quadFourArea x0 y0 x1 y1 x2 y2 x3 y3 ≤ quadE2 x0 y0 x1 y1 x2 y2 x3 y3 ∧
    -quadFourArea x0 y0 x1 y1 x2 y2 x3 y3 ≤ quadE2 x0 y0 x1 y1 x2 y2 x3 y3 := by
  have hp := quad_wirtinger_pos_sos x0 y0 x1 y1 x2 y2 x3 y3
  have hn := quad_wirtinger_neg_sos x0 y0 x1 y1 x2 y2 x3 y3
  have s1 := sq_nonneg (x0 - x1 + x2 - x3)
  have s2 := sq_nonneg (y0 - y1 + y2 - y3)
  have s3 := sq_nonneg ((x0 - x2) - (y1 - y3))
  have s4 := sq_nonneg ((y0 - y2) + (x1 - x3))
  have s5 := sq_nonneg ((x0 - x2) + (y1 - y3))
  have s6 := sq_nonneg ((y0 - y2) - (x1 - x3))
  constructor <;> omega

/-- Exact equality characterization for m=4:
    quadE2 = quadFourArea implies the quadrilateral is a positively oriented square
    (parallelogram z0-z1+z2-z3 = 0 with equal perpendicular diagonals). -/
theorem quad_wirtinger_equality_iff_square (x0 y0 x1 y1 x2 y2 x3 y3 : Int) :
    quadE2 x0 y0 x1 y1 x2 y2 x3 y3 = quadFourArea x0 y0 x1 y1 x2 y2 x3 y3 ↔
    (x0 - x1 + x2 - x3 = 0 ∧ y0 - y1 + y2 - y3 = 0 ∧
     x0 - x2 = y1 - y3 ∧ y0 - y2 = -(x1 - x3)) := by
  have hp := quad_wirtinger_pos_sos x0 y0 x1 y1 x2 y2 x3 y3
  have s1 := sq_nonneg (x0 - x1 + x2 - x3)
  have s2 := sq_nonneg (y0 - y1 + y2 - y3)
  have s3 := sq_nonneg ((x0 - x2) - (y1 - y3))
  have s4 := sq_nonneg ((y0 - y2) + (x1 - x3))
  constructor
  · intro heq
    have hsum0 :
        (x0 - x1 + x2 - x3) * (x0 - x1 + x2 - x3)
      + (y0 - y1 + y2 - y3) * (y0 - y1 + y2 - y3)
      + ((x0 - x2) - (y1 - y3)) * ((x0 - x2) - (y1 - y3))
      + ((y0 - y2) + (x1 - x3)) * ((y0 - y2) + (x1 - x3)) = 0 := by omega
    have hq1 : (x0 - x1 + x2 - x3) * (x0 - x1 + x2 - x3) = 0 := by omega
    have hq2 : (y0 - y1 + y2 - y3) * (y0 - y1 + y2 - y3) = 0 := by omega
    have hq3 : ((x0 - x2) - (y1 - y3)) * ((x0 - x2) - (y1 - y3)) = 0 := by omega
    have hq4 : ((y0 - y2) + (x1 - x3)) * ((y0 - y2) + (x1 - x3)) = 0 := by omega
    have z1 : x0 - x1 + x2 - x3 = 0 := by
      rcases Int.mul_eq_zero.mp hq1 with h | h <;> exact h
    have z2 : y0 - y1 + y2 - y3 = 0 := by
      rcases Int.mul_eq_zero.mp hq2 with h | h <;> exact h
    have z3 : (x0 - x2) - (y1 - y3) = 0 := by
      rcases Int.mul_eq_zero.mp hq3 with h | h <;> exact h
    have z4 : (y0 - y2) + (x1 - x3) = 0 := by
      rcases Int.mul_eq_zero.mp hq4 with h | h <;> exact h
    exact ⟨z1, z2, by omega, by omega⟩
  · rintro ⟨h1, h2, h3, h4⟩
    have h3' : (x0 - x2) - (y1 - y3) = 0 := by omega
    have h4' : (y0 - y2) + (x1 - x3) = 0 := by omega
    rw [h1, h2, h3', h4'] at hp
    omega

/-- Theorem 8.2 (m=3 Quadratic Action-Curvature Law):
    For any triangle with edges u=(a,b), v=(c,d), w=-(u+v),
    4 * (E_2^2 - 48 * A^2) = ((2c+a)^2 + (2d+b)^2 - 3(a^2+b^2))^2 + 12*((2c+a)a + (2d+b)b)^2 >= 0. -/
theorem triangle_l2_bound (a b c d : Int) :
    let E2 := 2 * (a * a + b * b + c * c + d * d + a * c + b * d)
    let twoA := a * d - b * c
    12 * (twoA * twoA) ≤ E2 * E2 := by
  dsimp only
  have h1 := sq_nonneg ((2 * c + a) * (2 * c + a) + (2 * d + b) * (2 * d + b) - 3 * (a * a + b * b))
  have h2 := sq_nonneg ((2 * c + a) * a + (2 * d + b) * b)
  have hpol :
      4 * ((2 * (a * a + b * b + c * c + d * d + a * c + b * d)) *
           (2 * (a * a + b * b + c * c + d * d + a * c + b * d))
           - 12 * ((a * d - b * c) * (a * d - b * c)))
      = ((2 * c + a) * (2 * c + a) + (2 * d + b) * (2 * d + b) - 3 * (a * a + b * b)) *
        ((2 * c + a) * (2 * c + a) + (2 * d + b) * (2 * d + b) - 3 * (a * a + b * b))
      + 12 * (((2 * c + a) * a + (2 * d + b) * b) * ((2 * c + a) * a + (2 * d + b) * b)) := by
    grind
  omega

/-! ## 5. Postselection Rare-Branch Normalization Bound (Appendix B, Eq. (20)) -/

/-- Exact cleared-denominator core of Appendix B:
    If p >= eta > 0, q >= eta > 0, and |p - q| <= d (so d >= 0),
    then eta * (d + |p - q|) <= 2 * d * p, i.e., (d + |p - q|) / p <= 2d / eta. -/
theorem postselection_rare_branch_bound (p q eta d diff_pq : Int)
    (heta : 0 < eta) (hp : eta ≤ p) (_hq : eta ≤ q)
    (_hdiff : diff_pq = p - q ∨ diff_pq = q - p)
    (hnonneg : 0 ≤ diff_pq) (hbound : diff_pq ≤ d) :
    eta * (d + diff_pq) ≤ 2 * d * p := by
  have hd : 0 ≤ d := by omega
  have h1 : eta * (d + diff_pq) ≤ eta * (2 * d) :=
    Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
  have h2 : eta * (2 * d) ≤ p * (2 * d) :=
    Int.mul_le_mul_of_nonneg_right hp (by omega)
  have h3 : p * (2 * d) = 2 * d * p := Int.mul_comm p (2 * d)
  omega

/-! ## 6. Section 9 Four-Kick Integer-Pauli Primitive Architecture (Eqs. (28)-(29)) -/

/-- Block 4x4 matrix written as 2x2 array of 2x2 blocks over Z[i]. -/
structure BlockMat4 where
  b00 : Mat2
  b01 : Mat2
  b10 : Mat2
  b11 : Mat2
deriving DecidableEq, Repr

namespace BlockMat4

def zero : BlockMat4 := ⟨0, 0, 0, 0⟩
def id   : BlockMat4 := ⟨Mat2.id, 0, 0, Mat2.id⟩
def blockDiag (A B : Mat2) : BlockMat4 := ⟨A, 0, 0, B⟩

def add (M N : BlockMat4) : BlockMat4 :=
  ⟨M.b00 + N.b00, M.b01 + N.b01, M.b10 + N.b10, M.b11 + N.b11⟩

def sub (M N : BlockMat4) : BlockMat4 :=
  ⟨M.b00 - N.b00, M.b01 - N.b01, M.b10 - N.b10, M.b11 - N.b11⟩

def neg (M : BlockMat4) : BlockMat4 :=
  ⟨-M.b00, -M.b01, -M.b10, -M.b11⟩

def smul (c : GaussInt) (M : BlockMat4) : BlockMat4 :=
  ⟨Mat2.smul c M.b00, Mat2.smul c M.b01, Mat2.smul c M.b10, Mat2.smul c M.b11⟩

def mul (M N : BlockMat4) : BlockMat4 :=
  ⟨M.b00 * N.b00 + M.b01 * N.b10, M.b00 * N.b01 + M.b01 * N.b11,
   M.b10 * N.b00 + M.b11 * N.b10, M.b10 * N.b01 + M.b11 * N.b11⟩

def tr (M : BlockMat4) : GaussInt := Mat2.tr M.b00 + Mat2.tr M.b11

/-- Block pinching E(M) = P_1 M P_1 + P_2 M P_2 onto A = M_2 (+) M_2. -/
def pinch (M : BlockMat4) : BlockMat4 := ⟨M.b00, 0, 0, M.b11⟩

def offPinch (M : BlockMat4) : BlockMat4 := ⟨0, M.b01, M.b10, 0⟩

def comm (M N : BlockMat4) : BlockMat4 := sub (mul M N) (mul N M)

instance : Zero BlockMat4 := ⟨zero⟩
instance : One  BlockMat4 := ⟨id⟩
instance : Add  BlockMat4 := ⟨add⟩
instance : Sub  BlockMat4 := ⟨sub⟩
instance : Neg  BlockMat4 := ⟨neg⟩
instance : Mul  BlockMat4 := ⟨mul⟩

theorem pinch_idempotent (M : BlockMat4) : pinch (pinch M) = pinch M := rfl

theorem pinch_trace_preserving (M : BlockMat4) : tr (pinch M) = tr M := rfl

/-- Leakage Gramian K_H(X) = E([H, (1-E)([H, X])]) for X in A. -/
def leakageK (H X : BlockMat4) : BlockMat4 :=
  pinch (comm H (offPinch (comm H (pinch X))))

/-- The four exact integer-Pauli Hamiltonians of Section 9, Eq. (28):
    (h_1, h_2, h_3, h_4) = (X, Z, -X, -Z), (V_1, V_2, V_3, V_4) = (I, X, Z, Y). -/
def H1 : BlockMat4 := ⟨Mat2.X, Mat2.id, Mat2.id, Mat2.X⟩
def H2 : BlockMat4 := ⟨Mat2.Z, Mat2.X,  Mat2.X,  Mat2.Z⟩
def H3 : BlockMat4 := ⟨-Mat2.X, Mat2.Z, Mat2.Z, -Mat2.X⟩
def H4 : BlockMat4 := ⟨-Mat2.Z, Mat2.Y, Mat2.Y, -Mat2.Z⟩

def sumLeakageK (X : BlockMat4) : BlockMat4 :=
  leakageK H1 X + leakageK H2 X + leakageK H3 X + leakageK H4 X

/-- Exact balance of the retained four-kick loop (h_1+h_2+h_3+h_4 = 0). -/
theorem arch_retained_balanced :
    pinch H1 + pinch H2 + pinch H3 + pinch H4 = 0 := by
  decide

/-- Forward geometric Hamiltonian in each qubit block: 2*H_geo^{fwd} = 4Y (so H_geo^{fwd} = 2Y). -/
theorem arch_twoHgeo_fwd :
    twoHgeo [Mat2.X, Mat2.Z, -Mat2.X, -Mat2.Z] = Mat2.smul (GaussInt.ofInt 4) Mat2.Y := by
  decide

/-- Reverse geometric Hamiltonian in each qubit block: 2*H_geo^{rev} = -4Y (so H_geo^{rev} = -2Y). -/
theorem arch_twoHgeo_rev :
    twoHgeo [-Mat2.Z, -Mat2.X, Mat2.Z, Mat2.X] = Mat2.smul (GaussInt.ofInt (-4)) Mat2.Y := by
  decide

/-- Forward-reverse inversion flux in each qubit block: F_{fwd,rev} = H_geo^{fwd} - H_geo^{rev} = 4Y,
    so 2*F_{fwd,rev} = 8Y and block-sum flux is 4Y (+) 4Y. -/
theorem arch_flux_fwd_rev :
    twoHgeo [Mat2.X, Mat2.Z, -Mat2.X, -Mat2.Z] - twoHgeo [-Mat2.Z, -Mat2.X, Mat2.Z, Mat2.X]
      = Mat2.smul (GaussInt.ofInt 8) Mat2.Y := by
  decide

/-- Exact saturation of both L^1 and L^2 action laws for the Section 9 square:
    vertices z0=(0,0), z1=(1,0), z2=(1,1), z3=(0,1) give E_2 = 4, 4*A = 4 = kappa, S_ret = 4. -/
theorem arch_saturates_wirtinger_and_action :
    quadE2 0 0 1 0 1 1 0 1 = 4 ∧ quadFourArea 0 0 1 0 1 1 0 1 = 4 := by
  decide

/-- Exact eigenvalues of K_sum = sum_{j=1}^4 K_j on the 8-dimensional orthogonal
    Pauli-block basis of A = M_2 (+) M_2 are {0, 8, 8, 8, 8, 8, 8, 16},
    so the half-Gram G = (1/2) K_sum has exact spectrum {0, 4, 4, 4, 4, 4, 4, 8}
    and spectral gap 4. -/
theorem arch_half_gram_spectrum_all_8 :
    sumLeakageK (blockDiag Mat2.id Mat2.id) = 0 ∧
    sumLeakageK (blockDiag Mat2.X  Mat2.X)  = smul (GaussInt.ofInt 8) (blockDiag Mat2.X  Mat2.X) ∧
    sumLeakageK (blockDiag Mat2.Y  Mat2.Y)  = smul (GaussInt.ofInt 8) (blockDiag Mat2.Y  Mat2.Y) ∧
    sumLeakageK (blockDiag Mat2.Z  Mat2.Z)  = smul (GaussInt.ofInt 8) (blockDiag Mat2.Z  Mat2.Z) ∧
    sumLeakageK (blockDiag Mat2.X  (-Mat2.X)) = smul (GaussInt.ofInt 8) (blockDiag Mat2.X  (-Mat2.X)) ∧
    sumLeakageK (blockDiag Mat2.Y  (-Mat2.Y)) = smul (GaussInt.ofInt 8) (blockDiag Mat2.Y  (-Mat2.Y)) ∧
    sumLeakageK (blockDiag Mat2.Z  (-Mat2.Z)) = smul (GaussInt.ofInt 8) (blockDiag Mat2.Z  (-Mat2.Z)) ∧
    sumLeakageK (blockDiag Mat2.id (-Mat2.id)) = smul (GaussInt.ofInt 16) (blockDiag Mat2.id (-Mat2.id)) := by
  decide

/-- Formal proof of primitivity (one-dimensional fixed-point algebra) for Section 9:
    Any retained operator X = A (+) B in A satisfying [V_j, X] = 0 for all four
    off-block couplings V_1 = I, V_2 = X, V_3 = Z, V_4 = Y MUST be a scalar multiple
    of the identity I_4 (i.e., A = B = c * I_2). -/
theorem arch_fixed_algebra_primitive (A B : Mat2)
    (hI : Mat2.id * B = A * Mat2.id)
    (hX : Mat2.X * B = A * Mat2.X)
    (hZ : Mat2.Z * B = A * Mat2.Z)
    (_hY : Mat2.Y * B = A * Mat2.Y) :
    A = B ∧ A = Mat2.diag A.m00 A.m00 := by
  have hAB : A = B := by
    have h00 := congrArg Mat2.m00 hI
    have h01 := congrArg Mat2.m01 hI
    have h10 := congrArg Mat2.m10 hI
    have h11 := congrArg Mat2.m11 hI
    ext
    · have := congrArg GaussInt.re h00; simp [Mat2.id] at this; omega
    · have := congrArg GaussInt.im h00; simp [Mat2.id] at this; omega
    · have := congrArg GaussInt.re h01; simp [Mat2.id] at this; omega
    · have := congrArg GaussInt.im h01; simp [Mat2.id] at this; omega
    · have := congrArg GaussInt.re h10; simp [Mat2.id] at this; omega
    · have := congrArg GaussInt.im h10; simp [Mat2.id] at this; omega
    · have := congrArg GaussInt.re h11; simp [Mat2.id] at this; omega
    · have := congrArg GaussInt.im h11; simp [Mat2.id] at this; omega
  subst hAB
  refine ⟨rfl, ?_⟩
  have hZ01 := congrArg Mat2.m01 hZ
  have hZ10 := congrArg Mat2.m10 hZ
  have hX01 := congrArg Mat2.m01 hX
  ext
  · rfl
  · rfl
  · have := congrArg GaussInt.re hZ01; simp [Mat2.Z, Mat2.diag] at this ⊢; omega
  · have := congrArg GaussInt.im hZ01; simp [Mat2.Z, Mat2.diag] at this ⊢; omega
  · have := congrArg GaussInt.re hZ10; simp [Mat2.Z, Mat2.diag] at this ⊢; omega
  · have := congrArg GaussInt.im hZ10; simp [Mat2.Z, Mat2.diag] at this ⊢; omega
  · have := congrArg GaussInt.re hX01; simp [Mat2.X, Mat2.diag] at this ⊢; omega
  · have := congrArg GaussInt.im hX01; simp [Mat2.X, Mat2.diag] at this ⊢; omega

end BlockMat4

end OperationalCurvature

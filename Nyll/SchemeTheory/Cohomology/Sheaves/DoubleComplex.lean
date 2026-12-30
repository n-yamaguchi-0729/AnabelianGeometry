/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.LinearAlgebra.Pi
public import Nyll.SchemeTheory.Cohomology.Cech.LinearConnectingMap

/-!
# Product totalization and the two iterated cohomologies

The operators on a diagonal separately square to zero. Moving one step
horizontally changes the vertical sign, so the two mixed paths cancel.
The same boundary construction serves each of the three cohomologies.
-/

@[expose] public section

noncomputable section

universe u

namespace DoubleComplex

/-- A first-quadrant double complex with commuting differentials and a common finite bound. -/
structure Bounded (R : Type u) [CommRing R] where
  /-- The module carrier in horizontal degree `p` and vertical degree `q`. -/
  C : ℕ → ℕ → Type u
  /-- The additive commutative group structure on each component. -/
  [abGrp : ∀ p q, AddCommGroup (C p q)]
  /-- The coefficient-ring module structure on each component. -/
  [modR : ∀ p q, Module R (C p q)]
  /-- The differential raising horizontal degree by one. -/
  dH : ∀ p q, C p q →ₗ[R] C (p + 1) q
  /-- The differential raising vertical degree by one. -/
  dV : ∀ p q, C p q →ₗ[R] C p (q + 1)
  /-- Consecutive horizontal differentials compose to zero. -/
  dH_sq : ∀ p q, dH (p + 1) q ∘ₗ dH p q = 0
  /-- Consecutive vertical differentials compose to zero. -/
  dV_sq : ∀ p q, dV p (q + 1) ∘ₗ dV p q = 0
  /-- The horizontal and vertical differentials commute. -/
  dHV_comm : ∀ p q, dV (p + 1) q ∘ₗ dH p q = dH p (q + 1) ∘ₗ dV p q
  /-- The common upper bound for both component degrees. -/
  N : ℕ
  /-- Components with either degree at least `N` are subsingletons. -/
  hBound : ∀ p q, N ≤ p ∨ N ≤ q → Subsingleton (C p q)

attribute [instance] Bounded.abGrp Bounded.modR

section Tot

variable {R : Type u} [CommRing R] (D : Bounded R)

/-- The pairs of nonnegative bidegrees with total degree `n`. -/
abbrev Diag (n : ℕ) : Type := {pq : ℕ × ℕ // pq.1 + pq.2 = n}

/-- The product of the components on the diagonal of total degree `n`. -/
abbrev Tot (n : ℕ) : Type u :=
  ∀ i : Diag n, D.C i.val.1 i.val.2

/-- Read the component immediately to the left, extending by zero at the axis. -/
def dTotH {n : ℕ} (i : Diag (n + 1)) :
    Tot D n →ₗ[R] D.C i.val.1 i.val.2 :=
  match i with
  | ⟨(0, _), _⟩ => 0
  | ⟨(p + 1, q), h⟩ =>
    D.dH p q ∘ₗ LinearMap.proj (R := R)
      (φ := fun j : Diag n => D.C j.val.1 j.val.2) ⟨(p, q), by omega⟩

/-- Read the component immediately below, before applying the vertical sign. -/
def dTotV {n : ℕ} (i : Diag (n + 1)) :
    Tot D n →ₗ[R] D.C i.val.1 i.val.2 :=
  match i with
  | ⟨(_, 0), _⟩ => 0
  | ⟨(p, q + 1), h⟩ =>
    D.dV p q ∘ₗ LinearMap.proj (R := R)
      (φ := fun j : Diag n => D.C j.val.1 j.val.2) ⟨(p, q), by omega⟩

/-- Use the column parity for the sign on the vertical operator. -/
def dTot (n : ℕ) : Tot D n →ₗ[R] Tot D (n + 1) :=
  LinearMap.pi (dTotH D (n := n)) +
    LinearMap.pi (fun i : Diag (n + 1) => (-1 : ℤ) ^ i.val.1 • dTotV D i)

/-- The total boundaries as a submodule of total cocycles, with no boundaries in degree zero. -/
def HTotB : (n : ℕ) → Submodule R (LinearMap.ker (dTot D n))
  | 0 => ⊥
  | k + 1 => LinearCech.boundaries (dTot D) k

/-- The cohomology of the total complex in degree `n`. -/
abbrev HTot (n : ℕ) : Type u :=
  LinearMap.ker (dTot D n) ⧸ HTotB D n

end Tot

section DTotGeneric

variable {R : Type u} [CommRing R] {D : Bounded R}

theorem dTot_apply_zero_succ {n q' : ℕ} (h : 0 + (q' + 1) = n + 1)
    (c : Tot D n) :
    dTot D n c ⟨(0, q' + 1), h⟩ = D.dV 0 q' (c ⟨(0, q'), by omega⟩) := by
  change 0 + (-1 : ℤ) ^ 0 • D.dV 0 q' (c ⟨(0, q'), by omega⟩) = _
  rw [pow_zero, one_smul, zero_add]

theorem dTot_apply_succ_zero {n p' : ℕ} (h : p' + 1 + 0 = n + 1)
    (c : Tot D n) :
    dTot D n c ⟨(p' + 1, 0), h⟩ = D.dH p' 0 (c ⟨(p', 0), by omega⟩) := by
  change D.dH p' 0 (c ⟨(p', 0), by omega⟩) + (-1 : ℤ) ^ (p' + 1) • (0 : D.C (p' + 1) 0) = _
  rw [smul_zero, add_zero]

theorem dTot_apply_succ_succ {n p' q' : ℕ} (h : p' + 1 + (q' + 1) = n + 1)
    (c : Tot D n) :
    dTot D n c ⟨(p' + 1, q' + 1), h⟩
      = D.dH p' (q' + 1) (c ⟨(p', q' + 1), by omega⟩)
        + ((-1 : ℤ) ^ (p' + 1)) • D.dV (p' + 1) q' (c ⟨(p' + 1, q'), by omega⟩) := by
  rfl

theorem dTot_comp_dTot (D : Bounded R) (n : ℕ) :
    dTot D (n + 1) ∘ₗ dTot D n = 0 := by
  refine LinearMap.ext fun x => ?_
  let across (k : ℕ) : Tot D k →ₗ[R] Tot D (k + 1) := LinearMap.pi (dTotH D)
  let up (k : ℕ) : Tot D k →ₗ[R] Tot D (k + 1) :=
    LinearMap.pi fun i => (-1 : ℤ) ^ i.val.1 • dTotV D i
  change (across (n + 1) + up (n + 1)) ((across n + up n) x) = 0
  have across_sq :
      across (n + 1) (across n x) = 0 := by
    funext i
    obtain ⟨⟨p, q⟩, h⟩ := i
    match p, h with
    | 0, _ => rfl
    | 1, _ => exact map_zero (D.dH 0 q)
    | p + 2, h => exact LinearMap.congr_fun (D.dH_sq p q) (x ⟨(p, q), by omega⟩)
  have up_sq :
      up (n + 1) (up n x) = 0 := by
    funext i
    obtain ⟨⟨p, q⟩, h⟩ := i
    let ε := (-1 : ℤ) ^ p
    match q, h with
    | 0, _ => exact smul_zero ε
    | 1, _ =>
      change ε • D.dV p 0 (ε • 0) = 0
      rw [smul_zero, map_zero, smul_zero]
    | q + 2, h =>
      let y := x ⟨(p, q), by omega⟩
      change ε • D.dV p (q + 1) (ε • D.dV p q y) = 0
      have hz : D.dV p (q + 1) (D.dV p q y) = 0 := LinearMap.congr_fun (D.dV_sq p q) y
      rw [map_zsmul, hz, smul_zero, smul_zero]
  have mixed :
      across (n + 1) (up n x) + up (n + 1) (across n x) = 0 := by
    funext i
    obtain ⟨⟨p, q⟩, h⟩ := i
    match p, q, h with
    | 0, 0, h => omega
    | 0, q + 1, _ =>
      change 0 + (-1 : ℤ) ^ 0 • D.dV 0 q 0 = 0
      rw [map_zero, smul_zero, zero_add]
    | p + 1, 0, _ =>
      change D.dH p 0 ((-1 : ℤ) ^ p • 0) + (-1 : ℤ) ^ (p + 1) • (0 : D.C (p + 1) 0) = 0
      rw [smul_zero, map_zero, smul_zero, zero_add]
    | p + 1, q + 1, h =>
      let y := x ⟨(p, q), by omega⟩
      change D.dH p (q + 1) ((-1 : ℤ) ^ p • D.dV p q y) +
        (-1 : ℤ) ^ (p + 1) • D.dV (p + 1) q (D.dH p q y) = 0
      have hs : D.dV (p + 1) q (D.dH p q y) = D.dH p (q + 1) (D.dV p q y) :=
        LinearMap.congr_fun (D.dHV_comm p q) y
      rw [hs, map_zsmul, pow_succ, mul_neg_one, neg_smul, add_neg_cancel]
  simp only [LinearMap.add_apply, map_add, across_sq, up_sq,
    zero_add, add_zero]
  exact (add_comm _ _).trans mixed

end DTotGeneric

section E2

variable {R : Type u} [CommRing R] (D : Bounded R)

/-- The vertical boundaries as a submodule of vertical cocycles in column `p`. -/
def colB (p : ℕ) : (q : ℕ) → Submodule R (LinearMap.ker (D.dV p q))
  | 0 => ⊥
  | k + 1 => LinearCech.boundaries (D.dV p) k

/-- The vertical cohomology of column `p` in degree `q`. -/
abbrev colH (p q : ℕ) : Type u :=
  LinearMap.ker (D.dV p q) ⧸ colB D p q

/-- Transport the primitive of a vertical boundary by the same row map. -/
def colHdH (p q : ℕ) : colH D p q →ₗ[R] colH D (p + 1) q := by
  refine Submodule.mapQ _ _ (LinearCech.cyclesMap (D.dV p) (D.dV (p + 1))
    (D.dH p) (fun k => (D.dHV_comm p k).symm) q) ?_
  cases q with
  | zero => exact bot_le
  | succ k =>
    rintro z ⟨w, hw⟩
    exact ⟨D.dH p k w, (LinearMap.congr_fun (D.dHV_comm p k) w).trans
      (congrArg (D.dH p (k + 1)) hw)⟩

/-- The horizontal boundaries within the cocycles of the induced column-cohomology differential. -/
def E₂IB :
    (p q : ℕ) → Submodule R (LinearMap.ker (colHdH D p q))
  | 0, _ => ⊥
  | k + 1, q => LinearCech.boundaries (A := fun a => colH D a q) (fun a => colHdH D a q) k

/-- The first second-page term, computed as horizontal cohomology of vertical cohomology. -/
abbrev E₂I (p q : ℕ) : Type u :=
  LinearMap.ker (colHdH D p q) ⧸ E₂IB D p q

/--
The bounded double complex obtained by exchanging the two component degrees and differentials.
-/
def transpose : Bounded R where
  C := fun p q => D.C q p
  dH := fun p q => D.dV q p
  dV := fun p q => D.dH q p
  dH_sq a b := D.dV_sq b a
  dV_sq a b := D.dH_sq b a
  dHV_comm a b := (D.dHV_comm b a).symm
  N := D.N
  hBound a b h := D.hBound b a h.symm

/-- The second second-page term, computed from the transposed double complex. -/
abbrev E₂II (p q : ℕ) : Type u :=
  E₂I (transpose D) q p

instance (p q : ℕ) : AddCommGroup (E₂I D p q) :=
  inferInstanceAs (AddCommGroup (_ ⧸ _))
instance (p q : ℕ) : Module R (E₂I D p q) :=
  inferInstanceAs (Module R (_ ⧸ _))
instance (p q : ℕ) : AddCommGroup (E₂II D p q) :=
  inferInstanceAs (AddCommGroup (_ ⧸ _))
instance (p q : ℕ) : Module R (E₂II D p q) :=
  inferInstanceAs (Module R (_ ⧸ _))

end E2

/-- A common model for page subquotients and consecutive filtration quotients.
The denominator is taken in the ambient module. -/
abbrev relativeQuotient {R : Type u} [CommRing R] {M : Type u}
    [AddCommGroup M] [Module R M] (A B : Submodule R M) : Type u :=
  A ⧸ B.comap A.subtype

/-- A presentation of a page term inside the corresponding second-page term. -/
structure SubQuot (R : Type u) [CommRing R] (M : Type u) [AddCommGroup M] [Module R M] where
  /-- The submodule whose elements represent the subquotient. -/
  Z : Submodule R M
  /-- The submodule of elements identified with zero in the subquotient. -/
  B : Submodule R M
  /-- The denominator submodule is contained in the numerator submodule. -/
  hBZ : B ≤ Z

/-- The quotient of the numerator by the denominator pulled back along its inclusion. -/
abbrev SubQuot.carrier {R : Type u} [CommRing R] {M : Type u} [AddCommGroup M] [Module R M]
    (s : SubQuot R M) : Type u := relativeQuotient s.Z s.B

/-- Subquotient and filtration data relating a second page to the graded modules `H`. -/
structure Convergence (R : Type u) [CommRing R]
    (E₂ : ℕ → ℕ → Type u) [∀ p q, AddCommGroup (E₂ p q)] [∀ p q, Module R (E₂ p q)]
    (H : ℕ → Type u) [∀ n, AddCommGroup (H n)] [∀ n, Module R (H n)] (N : ℕ) where
  /-- The limiting subquotient selected from each second-page term. -/
  Einf : ∀ p q, SubQuot R (E₂ p q)
  /-- Every element of a zeroth-row term belongs to the limiting numerator. -/
  hZ0 : ∀ p, (Einf p 0).Z = ⊤
  /-- The finite filtration of each zeroth-row term leading to its limiting denominator. -/
  Bfilt : ∀ p, Fin (N + 1) → Submodule R (E₂ p 0)
  /-- The denominator filtrations are increasing. -/
  Bfilt_mono : ∀ p, Monotone (Bfilt p)
  /-- Each denominator filtration starts at the zero submodule. -/
  Bfilt_bot : ∀ p, Bfilt p 0 = ⊥
  /-- Each denominator filtration ends at the limiting denominator. -/
  Bfilt_top : ∀ p, Bfilt p (Fin.last N) = (Einf p 0).B
  /-- Each successive denominator-filtration quotient is a subquotient of a positive-row term. -/
  Bfilt_gr : ∀ p (i : Fin N), ∃ p' q', 1 ≤ q' ∧ ∃ (s : SubQuot R (E₂ p' q')),
    Nonempty (relativeQuotient (Bfilt p i.succ) (Bfilt p i.castSucc)
      ≃ₗ[R] s.carrier)
  /-- The finite filtration on each module `H n`. -/
  Hfilt : ∀ n, Fin (N + 2) → Submodule R (H n)
  /-- The filtrations on `H` are increasing. -/
  Hfilt_mono : ∀ n, Monotone (Hfilt n)
  /-- Each filtration on `H` starts at the zero submodule. -/
  Hfilt_bot : ∀ n, Hfilt n 0 = ⊥
  /-- Each filtration on `H` ends at the whole module. -/
  Hfilt_top : ∀ n, Hfilt n (Fin.last (N + 1)) = ⊤
  /-- The designated quotient of the filtration on `H p` is the limiting zeroth-row subquotient. -/
  Hfilt_gr : ∀ (p : Fin (N + 1)),
    Nonempty (relativeQuotient (Hfilt p p.succ) (Hfilt p p.castSucc)
      ≃ₗ[R] (Einf p 0).carrier)

/-- The assertion that every bounded double complex admits the specified convergence data. -/
def BoundedSpectralSequence : Prop :=
  ∀ (R : Type u) [CommRing R] (D : Bounded R),
    Nonempty (Convergence R (E₂I D) (HTot D) D.N)

end DoubleComplex

end

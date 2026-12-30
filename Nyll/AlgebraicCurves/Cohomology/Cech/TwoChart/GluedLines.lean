/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.Cohomology.Cech.TwoChartCech
public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.Algebra.Algebra.Subalgebra.Prod

public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.Algebra.Algebra.Pi

/-! # A pair of lines identified at finitely many nodes

Use the algebra equalizer of the two arrays of evaluations. Both charts
come from the same construction, imposing membership of a translated
pair in the chosen Laurent half-line algebra.
-/

@[expose] public noncomputable section

open LaurentPolynomial
universe u

namespace TwoChartCech

variable (R : Type u) [CommRing R] {s : ℕ}

/-- Evaluation of Laurent polynomials at a unit. -/
abbrev levalUnit (u : Rˣ) := LaurentPolynomial.eval₂ (RingHom.id R) u

/-- Evaluation at a node as an algebra homomorphism. -/
def nodeEvaluation (u : Rˣ) : R[T;T⁻¹] →ₐ[R] R where
  toRingHom := levalUnit R u
  commutes' r := by
    change LaurentPolynomial.eval₂ (RingHom.id R) u (algebraMap R _ r) = _
    rw [LaurentPolynomial.algebraMap_apply, LaurentPolynomial.eval₂_C]
    rfl

/-- The subalgebra supported in the specified additive set of degrees. -/
def supportedDegrees (P : ℤ → Prop) (zero : P 0) (add : ∀ {i j}, P i → P j → P (i + j)) :
    Subalgebra R R[T;T⁻¹] where
  carrier := {f | ∀ d ∈ f.coeff.support, P d}
  algebraMap_mem' r := by
    intro d hd
    have sub : (LaurentPolynomial.C r).coeff.support ⊆ {0} := by
      rw [← LaurentPolynomial.single_eq_C, AddMonoidAlgebra.coeff_single]
      exact Finsupp.support_single_subset
    rw [LaurentPolynomial.algebraMap_apply] at hd
    exact (Finset.mem_singleton.mp (sub hd)).symm ▸ zero
  add_mem' := by
    intro f g a b d hd
    rw [AddMonoidAlgebra.coeff_add] at hd
    exact (Finset.mem_union.mp (Finsupp.support_add hd)).elim (a d) (b d)
  mul_mem' := by
    intro f g a b d hd
    obtain ⟨i, hi, j, hj, rfl⟩ :=
      Finset.mem_add.mp (AddMonoidAlgebra.support_coeff_mul_subset f g hd)
    exact add (a _ hi) (b _ hj)

/-- Polynomials in the coordinate. -/
def polyPart := supportedDegrees R (0 ≤ ·) le_rfl add_nonneg

/-- Polynomials in the inverse coordinate. -/
def invPolyPart := supportedDegrees R (· ≤ 0) le_rfl add_nonpos

theorem mem_polyPart_iff {f : R[T;T⁻¹]} : f ∈ polyPart R ↔ ∀ n ∈ f.coeff.support, 0 ≤ n := Iff.rfl

theorem mem_invPolyPart_iff {f : R[T;T⁻¹]} :
    f ∈ invPolyPart R ↔ ∀ n ∈ f.coeff.support, n ≤ 0 := Iff.rfl

/-- Pairs agreeing at the identified nodes. -/
def gluedLinesOverlap (a b : Fin s → Rˣ) : Subalgebra R (R[T;T⁻¹] × R[T;T⁻¹]) :=
  let p := (AlgHom.pi fun i => nodeEvaluation R (a i)).comp (AlgHom.fst R R[T;T⁻¹] R[T;T⁻¹])
  let q := (AlgHom.pi fun i => nodeEvaluation R (b i)).comp (AlgHom.snd R R[T;T⁻¹] R[T;T⁻¹])
  (AlgHom.equalizer p q).copy {z | ∀ i, levalUnit R (a i) z.1 = levalUnit R (b i) z.2}
    (Set.ext fun z => (show p z = q z ↔ ∀ i, p z i = q z i from funext_iff).symm)

/-- The part of the overlap algebra lying in a given chart. -/
def overlapChart (a b : Fin s → Rˣ) (A : Subalgebra R R[T;T⁻¹]) :=
  gluedLinesOverlap R a b ⊓ A.prod A

/-- The two charts of the glued lines. -/
@[reducible] def gluedLinesCover (a b : Fin s → Rˣ) : Cover.{u,u} R :=
  { A0 := ↥(overlapChart R a b (polyPart R))
    A1 := ↥(overlapChart R a b (invPolyPart R))
    A01 := ↥(gluedLinesOverlap R a b)
    ρ0 := Subalgebra.inclusion (inf_le_left : overlapChart R a b (polyPart R) ≤ _)
    ρ1 := Subalgebra.inclusion (inf_le_left : overlapChart R a b (invPolyPart R) ≤ _) }

variable {R} {a b lam : Fin s → Rˣ} {f g : R[T;T⁻¹] × R[T;T⁻¹]}

/-- The section values at each node differ by the prescribed gluing scalar. -/
def GluedCond (a b lam : Fin s → Rˣ) (z : R[T;T⁻¹] × R[T;T⁻¹]) : Prop :=
  ∀ i, levalUnit R (a i) z.1 = (lam i : R) * levalUnit R (b i) z.2

theorem GluedCond.add (hf : GluedCond a b lam f) (hg : GluedCond a b lam g) :
    GluedCond a b lam (f + g) :=
  fun i => (map_add (levalUnit R (a i)) f.1 g.1).trans ((congrArg₂ (· + ·) (hf i) (hg i)).trans (by
    rw [Prod.snd_add, map_add, mul_add]))

theorem GluedCond.zero (a b lam : Fin s → Rˣ) : GluedCond a b lam 0 :=
  fun i => (map_zero (levalUnit R (a i))).trans (by rw [Prod.snd_zero, map_zero, mul_zero])

theorem GluedCond.mul (hg : g ∈ gluedLinesOverlap R a b) (hf : GluedCond a b lam f) :
    GluedCond a b lam (g * f) := by
  intro i
  rw [Prod.fst_mul, Prod.snd_mul, map_mul, map_mul, hf i, hg i, mul_left_comm]

variable (R) (a b lam)

/-- Sections on the overlap subject to the gluing condition. -/
def gluedLinesM01 : Submodule ↥(gluedLinesOverlap R a b) (R[T;T⁻¹] × R[T;T⁻¹]) :=
  { carrier := {z | GluedCond a b lam z}
    zero_mem' := GluedCond.zero a b lam
    add_mem' := fun hf hg => GluedCond.add hf hg
    smul_mem' := fun r _ => GluedCond.mul r.property }

/-- Sections whose shifts are regular on a chart. -/
def chartSections (A : Subalgebra R R[T;T⁻¹])
    (shift : (R[T;T⁻¹] × R[T;T⁻¹]) →ₗ[R] (R[T;T⁻¹] × R[T;T⁻¹]))
    (linear : ∀ x y, shift (x * y) = x * shift y) :
    Submodule ↥(overlapChart R a b A) (R[T;T⁻¹] × R[T;T⁻¹]) where
  carrier := {z | GluedCond a b lam z ∧ shift z ∈ A.prod A}
  zero_mem' := ⟨GluedCond.zero a b lam, by rw [map_zero]; exact (A.prod A).zero_mem⟩
  add_mem' := fun hf hg => ⟨GluedCond.add hf.1 hg.1, by
    rw [map_add]; exact (A.prod A).add_mem hf.2 hg.2⟩
  smul_mem' := fun r z hz => ⟨GluedCond.mul r.property.1 hz.1, by
    change shift (r.val * z) ∈ _
    rw [linear]
    exact (A.prod A).mul_mem r.property.2 hz.2⟩

/-- Sections on the coordinate chart. -/
def gluedLinesM0 := chartSections R a b lam (polyPart R) LinearMap.id (fun _ _ => rfl)

/-- Sections on the inverse chart with the prescribed twists. -/
def gluedLinesM1 (n m : ℤ) := chartSections R a b lam (invPolyPart R)
  (LinearMap.mulRight R (T (-n), T (-m))) (fun x y => mul_assoc x y _)

/-- Restriction from a chart to the overlap. -/
def chartRestriction (A : Subalgebra R R[T;T⁻¹])
    (shift : (R[T;T⁻¹] × R[T;T⁻¹]) →ₗ[R] (R[T;T⁻¹] × R[T;T⁻¹]))
    (linear : ∀ x y, shift (x * y) = x * shift y) :
    ↥(chartSections R a b lam A shift linear) →ₗ[R] ↥(gluedLinesM01 R a b lam) :=
  Submodule.inclusion (show (chartSections R a b lam A shift linear).restrictScalars R ≤
    (gluedLinesM01 R a b lam).restrictScalars R from fun _ hz => hz.1)

/-- The two-chart presentation of the twisted sections. -/
def gluedLinesSections (n m : ℤ) : Sections.{u,u,u} (gluedLinesCover R a b) where
  M0 := ↥(gluedLinesM0 R a b lam)
  M1 := ↥(gluedLinesM1 R a b lam n m)
  M01 := ↥(gluedLinesM01 R a b lam)
  r0 := by exact chartRestriction R a b lam (polyPart R) LinearMap.id (fun _ _ => rfl)
  r1 := by
    exact chartRestriction R a b lam (invPolyPart R)
      (LinearMap.mulRight R (T (-n), T (-m))) (fun x y => mul_assoc x y _)
  r0_smul := fun _ _ => rfl
  r1_smul := fun _ _ => rfl

end TwoChartCech

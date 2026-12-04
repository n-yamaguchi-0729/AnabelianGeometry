/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FunctionField.SemilocalAffineIdentities
public import Nyll.AnabelianGeometry.FunctionField.CofiniteValueExtension
public import Nyll.AlgebraicCurves.Places.ValuationRings.FiniteSetOfNotMemToValuationSubringOrEvalAtMem

/-!
# Actual cofinite values of minimal semilocal units

For a source minimal unit, exclude the finite fibers of its actual boundary
values. At every remaining original place, subtracting its residue value is
an actual semilocal unit. The exact affine identity and original integer-order
comparison then prove the corresponding residue value of its image.
-/

public section

open AlgebraicCurve Module Filter

namespace AnabelianGeometry.FunctionField

variable {K F K₂ F₂ : Type*} [Field K] [Field F] [Algebra K F]
  [Field K₂] [Field F₂] [Algebra K₂ F₂]
  [IsCurveOver K F] [IsCurveOver K₂ F₂] [IsAlgClosed K] [IsAlgClosed K₂]
  [Algebra.EssFiniteType K F] [Algebra.EssFiniteType K₂ F₂]

/-- The original unit comparison preserves the values of a separating
minimal unit outside an explicitly finite exceptional set. The shifted unit
needed for the order comparison is constructed inside this proof. -/
theorem cofiniteValueCorrespondence_semilocalMinimalUnit
    (hC : ConstantsAreBase K F) (hC₂ : ConstantsAreBase K₂ F₂)
    (S : Finset (Place K F)) (S₂ : Finset (Place K₂ F₂))
    (hS : 3 ≤ S.card) (hS₂ : S₂.Nonempty)
    (e : semilocalUnits (S : Set (Place K F)) ≃*
      semilocalUnits (S₂ : Set (Place K₂ F₂)))
    (v : Place K F ≃ Place K₂ F₂)
    (hord : ∀ P u, (v P).ord ((e u).val : F₂) = P.ord (u.val : F))
    (hunit : ∀ P ∈ S, ∀ u : semilocalUnits (S : Set (Place K F)),
      P.HasValue (u.val : F) 1 → (v P).HasValue ((e u).val : F₂) 1)
    (x : semilocalUnits (S : Set (Place K F)))
    (hx : IsMinimal (K := K) (x.val : F))
    (P Q : Place K F) (hP : P ∈ S) (hQ : Q ∈ S)
    (c d : Kˣ) (hcd : (c : K) ≠ (d : K))
    (hxc : P.HasValue (x.val : F) (c : K))
    (hxd : Q.HasValue (x.val : F) (d : K)) :
    CofiniteValueCorrespondence
      (semilocalConstantRingEquiv hC hC₂ S S₂ hS hS₂ e v hord hunit).toRingHom v
      (x.val : F) ((e x).val : F₂) := by
  classical
  have : Nonempty (Place K F) := ⟨P⟩
  have : FiniteDimensional K (LSpace (0 : Divisor K F)) := finiteDimensional_lSpace_zero K F
  have hnc : (x.val : F) ∉ Set.range (algebraMap K F) := hx.not_constant hC
  have hRat (R : Place K F) : R.IsRational :=
    R.isRational_iff_deg_eq_one.mpr (IsCurveOver.deg_eq_one_of_isAlgClosed R)
  let σ : K ≃+* K₂ := semilocalConstantRingEquiv hC hC₂ S S₂ hS hS₂ e v hord hunit
  let B : Finset K := S.image (fun R => R.evalAt (x.val : F))
  have hfinite := Place.finite_setOf_not_mem_toValuationSubring_or_evalAt_mem
    hRat (x.val : F) hnc B
  apply hfinite.eventually_cofinite_notMem.mono
  intro R hR
  have hmem : (x.val : F) ∈ R.toValuationSubring := by
    by_contra hmem
    exact hR (Or.inl hmem)
  let a : K := R.evalAt (x.val : F)
  have haB : a ∉ B := fun ha => hR (Or.inr ha)
  have hvalue : R.HasValue (x.val : F) a :=
    R.hasValue_evalAt_of_ord_nonneg (hRat R) (x.val : F) x.val.ne_zero
      (R.ord_nonneg_of_mem hmem)
  have hshift0 : (x.val : F) - algebraMap K F a ≠ 0 :=
    fun h => hnc ⟨a, (sub_eq_zero.mp h).symm⟩
  have hshift : Units.mk0 ((x.val : F) - algebraMap K F a) hshift0 ∈
      semilocalUnits (S : Set (Place K F)) := by
    intro T hT
    change T.ord ((x.val : F) - algebraMap K F a) = 0
    have hTvalue := T.hasValue_evalAt_of_ord_nonneg (hRat T) (x.val : F) x.val.ne_zero
      (by rw [x.property T hT])
    have havoid : T.evalAt (x.val : F) ≠ a := by
      intro h
      apply haB
      exact Finset.mem_image.mpr ⟨T, hT, h⟩
    exact (hTvalue.sub (T.hasValue_algebraMap a)).ord_eq_zero (sub_ne_zero.mpr havoid)
  let y : semilocalUnits (S : Set (Place K F)) :=
    ⟨Units.mk0 ((x.val : F) - algebraMap K F a) hshift0, hshift⟩
  have hy : (y.val : F) = (x.val : F) - algebraMap K F a := rfl
  have hexpr := semilocalUnits_map_affine_of_two_boundary_values hC hC₂ S S₂ hS hS₂
    e v hord hunit x y hx P Q hP hQ c d hcd hxc hxd 1 (-a)
    (by rw [hy, map_one, one_mul, map_neg, sub_eq_add_neg])
  have hye : ((e y).val : F₂) = ((e x).val : F₂) - algebraMap K₂ F₂ (σ a) := by
    simpa only [map_one, one_mul, map_neg, sub_eq_add_neg] using hexpr
  have hpos : 0 < R.ord ((x.val : F) - algebraMap K F a) :=
    ((R.hasValue_iff_mem_and_eq_or_ord_sub_pos (x.val : F) a).mp hvalue).2.resolve_left
      (fun h => hnc ⟨a, h.symm⟩)
  refine ⟨a, hvalue, ?_⟩
  apply ((v R).hasValue_iff_mem_and_eq_or_ord_sub_pos ((e x).val : F₂) (σ a)).mpr
  refine ⟨(v R).mem_of_ord_nonneg (e x).val.ne_zero ?_, Or.inr ?_⟩
  · rw [hord R x]
    exact R.ord_nonneg_of_mem hmem
  · rw [← hye, hord R y, hy]
    exact hpos

end AnabelianGeometry.FunctionField

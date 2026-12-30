/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Cohomology.Adelic.Index
public import Nyll.AlgebraicCurves.Places.Evaluation.Evaluation
public import Nyll.AlgebraicCurves.Places.Basic
public import Nyll.AlgebraicCurves.Divisors.Degree.DegreeArithmetic

/-!
# Detecting global constants by reduction at one place

A nonzero global section has order zero at each positive-degree place.
Thus matching the residue of a constant suffices for equality, even when
the residue field is larger than the base field.
-/

@[expose] public section

namespace AlgebraicCurve.Place

variable {K F : Type*} [Field K] [Field F] [Algebra K F] [HasPrincipalDivisors K F]

theorem ord_zero_of_global_section (v : Place K F) (hv : v.deg ≠ 0)
    {f : F} (hf : f ∈ LSpace (0 : Divisor K F)) (hne : f ≠ 0) : v.ord f = 0 := by
  obtain ⟨D, coeff, degree⟩ := HasPrincipalDivisors.exists_divisor (K := K) f hne
  have effective (w : Place K F) : 0 ≤ D w := by
    rw [coeff w]
    simpa only [zero_apply, neg_zero] using
      (mem_lSpace_iff_ord.mp hf).resolve_left hne w
  rw [Divisor.degree_eq_sum_support] at degree
  have weight : ∀ w ∈ D.support, 0 ≤ D w * (w.deg : ℤ) := fun w _ =>
    mul_nonneg (effective w) (Int.natCast_nonneg w.deg)
  have terms := (Finset.sum_eq_zero_iff_of_nonneg weight).mp degree
  rw [← coeff v]
  by_contra h
  have vanish := terms v (Finsupp.mem_support_iff.mpr h)
  exact mul_ne_zero h (Int.ofNat_ne_zero.mpr hv) vanish

theorem global_section_eq_constant (v : Place K F) (hv : v.deg ≠ 0)
    {f : F} (hf : f ∈ LSpace (0 : Divisor K F)) (a : v.toValuationSubring)
    (ha : (a : F) = f) (c : K)
    (hc : algebraMap K v.ResidueField c = IsLocalRing.residue _ a) :
    f = algebraMap K F c := by
  subst f
  by_contra h
  have hn := sub_ne_zero.mpr h
  have order := v.ord_zero_of_global_section hv
    ((LSpace (0 : Divisor K F)).sub_mem hf (algebraMap_mem_lSpace_zero c)) hn
  apply v.residue_ne_zero_of_ord_eq_zero hn order
  have lift : (⟨(a : F) - algebraMap K F c, v.mem_of_ord_nonneg hn order.ge⟩ :
      v.toValuationSubring) = a - algebraMap K v.toValuationSubring c := by
    apply Subtype.ext
    change (a : F) - algebraMap K F c = (a : F) - (algebraMap K v.toValuationSubring c : F)
    rw [coe_algebraMap]
  rw [lift, map_sub, sub_eq_zero, ← hc, IsScalarTower.algebraMap_apply K v.toValuationSubring
    v.ResidueField, IsLocalRing.ResidueField.algebraMap_eq]

end AlgebraicCurve.Place

namespace AlgebraicCurves.FunctionFields.Proofs.ConstantsAreBase_of_exists_isRational

open _root_.AlgebraicCurve

namespace AlgebraicCurve

namespace Place

variable {K F : Type*} [Field K] [Field F] [Algebra K F] [HasPrincipalDivisors K F]

theorem eq_algebraMap_of_forall_ord_nonneg_s17 (v₀ : Place K F) (hrat : v₀.IsRational)
    (hdeg : v₀.deg ≠ 0) {g : F} (hg : g ≠ 0) (hord : ∀ v : Place K F, 0 ≤ v.ord g) :
    ∃ c : K, g = algebraMap K F c := by
  have regular : g ∈ LSpace (0 : Divisor K F) := by
    apply mem_lSpace_iff_ord.mpr
    exact Or.inr fun w => by simpa only [zero_apply, neg_zero] using hord w
  let a : v₀.toValuationSubring := ⟨g, v₀.mem_of_ord_nonneg hg (hord v₀)⟩
  obtain ⟨c, hc⟩ := hrat (IsLocalRing.residue _ a)
  exact ⟨c, v₀.global_section_eq_constant hdeg regular a rfl c hc⟩

end Place

theorem constantsAreBase_of_exists_isRational_s17 {K F : Type*} [Field K] [Field F] [Algebra K F]
    [HasPrincipalDivisors K F]
    (v₀ : Place K F) (hrat : v₀.IsRational) (hdeg : v₀.deg ≠ 0) :
    ConstantsAreBase K F := by
  apply le_antisymm
  · intro f hf
    have hmem : f ∈ v₀.toValuationSubring := by
      apply v₀.mem_iff_adicValuation_le_one.mpr
      simpa only [zero_apply, WithZero.exp_zero] using mem_lSpace_iff.mp hf v₀
    exact ⟨v₀.evalAt f, (v₀.global_section_eq_constant hdeg hf ⟨f, hmem⟩ rfl _
      (v₀.algebraMap_evalAt hrat hmem)).symm⟩
  · rintro _ ⟨c, rfl⟩
    exact algebraMap_mem_lSpace_zero c

end AlgebraicCurve

theorem _root_.AlgebraicCurve.constantsAreBase_of_exists_isRational {K F : Type*} [Field K]
  [Field F] [Algebra K F]
    [AlgebraicCurve.HasPrincipalDivisors K F]
    (v₀ : AlgebraicCurve.Place K F) (hrat : v₀.IsRational) (hdeg : v₀.deg ≠ 0) :
    AlgebraicCurve.ConstantsAreBase K F :=
  AlgebraicCurve.constantsAreBase_of_exists_isRational_s17 v₀ hrat hdeg
end AlgebraicCurves.FunctionFields.Proofs.ConstantsAreBase_of_exists_isRational

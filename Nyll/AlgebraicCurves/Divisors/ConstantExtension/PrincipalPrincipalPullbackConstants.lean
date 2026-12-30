/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Cohomology.RiemannRoch.BaseChange.LSpacePullbackConstantsEqSpan
public import Nyll.AlgebraicCurves.Cohomology.RiemannRoch.Spaces.MulMemLSpaceAdd

/-! # Detecting principality by opposite linear systems -/

@[expose] public section

namespace AlgebraicCurve.Divisor

theorem principal_iff_opposite_sections {k L : Type*} [Field k] [Field L] [Algebra k L]
    (constants : ConstantsAreBase k L) (D : Divisor k L) :
    D.IsPrincipal ↔ LSpace D ≠ ⊥ ∧ LSpace (-D) ≠ ⊥ := by
  constructor
  · rintro ⟨x, nx, ord⟩
    constructor
    · apply (Submodule.ne_bot_iff _).mpr
      refine ⟨x⁻¹, mem_lSpace_iff_ord.mpr (.inr fun v => ?_), inv_ne_zero nx⟩
      rw [v.ord_inv, ord]
    · apply (Submodule.ne_bot_iff _).mpr
      refine ⟨x, mem_lSpace_iff_ord.mpr (.inr fun v => ?_), nx⟩
      rw [neg_apply, neg_neg, ord]
  · rintro ⟨left, right⟩
    obtain ⟨a, ha, na⟩ := (Submodule.ne_bot_iff _).mp left
    obtain ⟨b, hb, nb⟩ := (Submodule.ne_bot_iff _).mp right
    have product := mul_mem_lSpace_add ha hb
    rw [add_neg_cancel, constants] at product
    obtain ⟨c, hc⟩ := LinearMap.mem_range.mp product
    refine ⟨b, nb, fun v => ?_⟩
    have balance : v.ord a + v.ord b = 0 := by
      rw [← v.ord_mul na nb, ← hc]
      exact v.ord_algebraMap c
    have lower := (mem_lSpace_iff_ord.mp ha).resolve_left na v
    have upper := (mem_lSpace_iff_ord.mp hb).resolve_left nb v
    rw [neg_apply] at upper
    omega

/-- A divisor homomorphism whose sections are generated after scalar extension
reflects principality. Only the original field needs the constant-field hypothesis. -/
theorem principal_of_span_sections {K K' F F' : Type*}
    [Field K] [Field K'] [Field F] [Field F'] [Algebra K F] [Algebra K' F'] [Algebra F F']
    (T : Divisor K F →+ Divisor K' F') (hC : ConstantsAreBase K F)
    (span : ∀ E, LSpace (T E) ≤ Submodule.span K' (algebraMap F F' '' (LSpace E : Set F)))
    {D : Divisor K F} (hD : (T D).IsPrincipal) : D.IsPrincipal := by
  have reflect (E : Divisor K F) (f : F') (nz : f ≠ 0)
      (sectionUp : f ∈ LSpace (T E)) : LSpace E ≠ ⊥ := by
    intro trivial
    have generated := span E sectionUp
    rw [trivial] at generated
    have image : algebraMap F F' '' (↑(⊥ : Submodule K F) : Set F) = {0} := by
      change algebraMap F F' '' ({0} : Set F) = {0}
      rw [Set.image_singleton, map_zero]
    rw [image, Submodule.span_zero_singleton, Submodule.mem_bot] at generated
    exact nz generated
  obtain ⟨f, nz, order⟩ := hD
  apply (principal_iff_opposite_sections hC D).mpr
  refine ⟨reflect D _ (inv_ne_zero nz) ?_, reflect (-D) f nz ?_⟩
  · exact mem_lSpace_iff_ord.mpr (.inr fun v => by rw [v.ord_inv, order])
  · rw [map_neg]
    exact mem_lSpace_iff_ord.mpr (.inr fun v => by rw [neg_apply, neg_neg, order])

open AlgebraicCurves.FunctionFields.Proofs
open LinearIndependent_algebraMap_of_constantsAreBase_of_isAlgebraic

theorem isPrincipal_of_isPrincipal_pullbackConstants_of_isConstantFieldExtension
    {K K' F F' : Type*} [Field K] [Field K'] [Field F] [Field F']
    [Algebra K K'] [Algebra K' F'] [Algebra K F'] [IsScalarTower K K' F']
    [Algebra K F] [Algebra F F'] [IsScalarTower K F F']
    [Algebra.IsAlgebraic K K'] [Algebra.IsSeparable K K'] [Algebra.IsIntegral F F']
    [AlgebraicCurve.HasPrincipalDivisors K' F']
    (hgen : Algebra.adjoin F (Set.range (algebraMap K' F')) = ⊤)
    (hC : AlgebraicCurve.ConstantsAreBase K F)
    {D : AlgebraicCurve.Divisor K F}
    (hD : (AlgebraicCurve.Divisor.pullbackConstants K' F' D).IsPrincipal) :
    D.IsPrincipal := by
  refine principal_of_span_sections (pullbackConstants K' F') hC ?_ hD
  intro E
  exact le_of_eq (lSpace_pullbackConstants_eq_span_of_isConstantFieldExtension hgen
    (LdCab.mem_range_of_isAlgebraic hC) E)

end AlgebraicCurve.Divisor

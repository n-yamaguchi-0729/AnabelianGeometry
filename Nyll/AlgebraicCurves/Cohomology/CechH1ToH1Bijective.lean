/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Divisors.ClassGroup.ClassGroup
public import Nyll.AlgebraicCurves.Cohomology.Adelic.Repartitions
public import Nyll.AlgebraicCurves.FunctionFields.Transcendence.CurveOver
public import Nyll.AlgebraicCurves.Cohomology.Adelic.Index
public import Nyll.SchemeTheory.Cohomology.Cech.TwoChartCech
public import Nyll.AlgebraicCurves.Cohomology.Cech.DivisorSections
public import Nyll.AlgebraicCurves.Cohomology.MemAdeleSpaceIffMemRepartitions
public import Nyll.AlgebraicCurves.Cohomology.RiemannRoch.Index.AdicValuationSubLeRiemannGenus

public import Nyll.AlgebraicCurves.Cohomology.CechH1ToH1MkEqCechH1ToH1Mk

/-! # A symmetric approximation proof of the Čech comparison -/

public section

namespace AlgebraicCurve

theorem cechH1ToH1_injective {K F : Type*} [Field K] [Field F] [Algebra K F]
    {S T : Set (Place K F)} (cover : S ∪ T = Set.univ) (D : Divisor K F) :
    Function.Injective (cechH1ToH1 cover D) := by
  refine (injective_iff_map_eq_zero _).mpr ?_
  intro x hx
  obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  obtain ⟨a, b, ha, hb, eq⟩ := (cechClass_iff cover 0 f).mp hx
  have localSection {U : Set (Place K F)} {g : F} (h : Approximates D 0 U g) :
      g ∈ lSpaceOn U D := by
    intro v i
    have e := h v i
    change v.adicValuation (0 - g) ≤ _ at e
    rwa [zero_sub, Valuation.map_neg] at e
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  refine ⟨(⟨a, localSection ha⟩, ⟨b, localSection hb⟩), Subtype.ext ?_⟩
  rw [coe_cechDiff_apply]
  exact eq

theorem cechH1ToH1_bijective {K F : Type*} [Field K] [Field F] [Algebra K F]
    [IsCurveOver K F]
    [FiniteDimensional K ↥(LSpace (0 : Divisor K F))]
    {γ : ℤ} {D₀ : Divisor K F} (h : RiemannGenusReachedAt γ D₀)
    {S₀ S₁ : Set (Place K F)} (hcover : S₀ ∪ S₁ = Set.univ) (h₀ : ∃ v, v ∉ S₀) (h₁ : ∃ v, v ∉ S₁)
    (D : Divisor K F) :
    Function.Bijective (cechH1ToH1 hcover D) := by
  refine ⟨cechH1ToH1_injective hcover D, ?_⟩
  intro x
  obtain ⟨α, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  obtain ⟨E, bound⟩ := mem_adeleSpace_iff.mp
    (mem_adeleSpace_iff_mem_repartitions.mpr α.property)
  have approx (S : Set (Place K F)) (missing : ∃ v, v ∉ S) : ∃ a, Approximates D α S a := by
    obtain ⟨v, hv⟩ := missing
    apply exists_forall_adicValuation_sub_le_of_riemannGenusReachedAt h S hv D α.val
    apply (E - D).support.finite_toSet.subset
    intro w hw
    apply Finsupp.mem_support_iff.mpr
    rw [sub_apply, sub_ne_zero]
    intro same
    exact hw.2 (same ▸ mem_adeleBdd.mp bound w)
  obtain ⟨a, ha⟩ := approx S₀ h₀
  obtain ⟨b, hb⟩ := approx S₁ h₁
  let f : lSpaceOn (S₀ ∩ S₁) D := ⟨b - a, ha.difference hb⟩
  exact ⟨Submodule.Quotient.mk f, (cechClass_iff hcover α f).mpr ⟨a, b, ha, hb, rfl⟩⟩

end AlgebraicCurve

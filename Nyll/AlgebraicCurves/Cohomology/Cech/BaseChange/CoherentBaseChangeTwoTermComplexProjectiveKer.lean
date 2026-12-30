/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.Module.Projective
public import Mathlib.RingTheory.Nilpotent.Defs
public import Nyll.SchemeTheory.Cohomology.Sheaves.CoherentBaseChange
public import Mathlib.Algebra.Module.FinitePresentation
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dimension.RankNullity
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
public import Mathlib.LinearAlgebra.TensorProduct.Pi
public import Mathlib.LinearAlgebra.TensorProduct.RightExactness
public import Mathlib.RingTheory.TensorProduct.Finite
public import Mathlib.RingTheory.TensorProduct.Free
public import Mathlib.RingTheory.Support
public import Mathlib.RingTheory.LocalRing.Module
public import Mathlib.RingTheory.LocalProperties.Projective
public import Mathlib.RingTheory.LocalProperties.Reduced
public import Mathlib.RingTheory.Localization.Integer
public import Mathlib.RingTheory.Localization.Ideal
public import Mathlib.RingTheory.Localization.BaseChange
public import Mathlib.RingTheory.Nilpotent.Lemmas
public import Mathlib.RingTheory.Noetherian.Basic

public import Mathlib.RingTheory.Flat.EquationalCriterion
public import Mathlib.RingTheory.Flat.Equalizer
public import Nyll.SchemeTheory.Cohomology.Cech.TwoChartCech
public import StacksFrontier.RingTheory.Module.Projective.LocallyConstantRank
import Mathlib.LinearAlgebra.TensorProduct.Quotient

/-!
# Projective kernels of two-term complexes over reduced rings

The Stacks fibre criterion makes the cokernel projective when the fibre
kernel dimensions are constant. The two short exact sequences through the
image then give projectivity of the kernel and arbitrary base change.
-/

@[expose] public section

open scoped TensorProduct

universe u v w

namespace TwoChartCech

private theorem projective_ker_of_surjective
    {R : Type u} [CommRing R] {M N : Type v} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] [Module.Projective R M] [Module.Projective R N]
    (d : M →ₗ[R] N) (hd : Function.Surjective d) : Module.Projective R (LinearMap.ker d) := by
  have hSplit := d.exact_subtype_ker_map.split_tfae (LinearMap.ker d).subtype_injective hd
  obtain ⟨r, hr⟩ :=
    (hSplit.out 1 2).mp (d.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hd))
  exact Module.Projective.of_split (LinearMap.ker d).subtype r hr

private theorem projective_range_of_projective_cokernel
    {R : Type u} [CommRing R] {M N : Type v} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] [Module.Projective R N]
    (d : M →ₗ[R] N) [Module.Projective R (N ⧸ LinearMap.range d)] :
    Module.Projective R (LinearMap.range d) :=
  Submodule.ker_mkQ (LinearMap.range d) ▸
    projective_ker_of_surjective (LinearMap.range d).mkQ (Submodule.mkQ_surjective _)

/-- A map between projective modules with projective cokernel has projective kernel. -/
theorem projective_ker_of_projective_cokernel
    {R : Type u} [CommRing R] {M N : Type v} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] [Module.Projective R M] [Module.Projective R N]
    (d : M →ₗ[R] N) [Module.Projective R (N ⧸ LinearMap.range d)] :
    Module.Projective R (LinearMap.ker d) := by
  have := projective_range_of_projective_cokernel d
  exact LinearMap.ker_rangeRestrict d ▸
    projective_ker_of_surjective d.rangeRestrict (LinearMap.surjective_rangeRestrict d)

/-- A projective cokernel and projective target give arbitrary kernel base change. -/
theorem kerBaseChangeHom_bijective_of_projective_cokernel
    {R : Type u} [CommRing R] {M N : Type v} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] [Module.Projective R N]
    (d : M →ₗ[R] N) [Module.Projective R (N ⧸ LinearMap.range d)]
    (A : Type w) [CommRing A] [Algebra R A] : Function.Bijective (kerBaseChangeHom d A) := by
  let J := LinearMap.range d
  let q := J.mkQ
  let d' := d.rangeRestrict
  have := projective_range_of_projective_cokernel d
  have hq : Function.Exact J.subtype q := by
    rw [LinearMap.exact_iff, Submodule.range_subtype]
    exact Submodule.ker_mkQ J
  have hι : Function.Injective (J.subtype.baseChange A) := by
    rw [LinearMap.baseChange_eq_lTensor]
    exact LinearMap.lTensor_injective_of_exact_of_flat q (Submodule.mkQ_surjective _) _
      J.subtype_injective hq A
  have hsub := (LinearMap.ker d').subtype_injective
  have hs := LinearMap.surjective_rangeRestrict d
  have hkernel : LinearMap.ker d' = LinearMap.ker d := LinearMap.ker_rangeRestrict d
  have hinj : Function.Injective ((LinearMap.ker d).subtype.baseChange A) := by
    rw [← hkernel, LinearMap.baseChange_eq_lTensor]
    exact LinearMap.lTensor_injective_of_exact_of_flat d' hs _ hsub d'.exact_subtype_ker_map A
  have hexact : Function.Exact ((LinearMap.ker d).subtype.baseChange A) (d'.baseChange A) := by
    rw [← hkernel, LinearMap.baseChange_eq_lTensor, LinearMap.baseChange_eq_lTensor]
    exact lTensor_exact A d'.exact_subtype_ker_map hs
  refine ⟨fun x y h => hinj (congrArg Subtype.val h), fun z => ?_⟩
  have hz : d'.baseChange A z.val = 0 := hι (by
    rw [map_zero, ← LinearMap.comp_apply, ← LinearMap.baseChange_comp]
    exact z.property)
  obtain ⟨x, hx⟩ := (hexact z.val).mp hz
  exact ⟨x, Subtype.ext hx⟩

end TwoChartCech

namespace CoherentBaseChange.TwoTermComplex

variable {R : Type u} [CommRing R] (G : TwoTermComplex.{u, v} R)

/-- The cokernel of the differential. -/
abbrev coker : Type v := G.C1 ⧸ LinearMap.range G.d

scoped instance coker_finitePresentation : Module.FinitePresentation R G.coker :=
  have : Module.FinitePresentation R G.C1 := Module.finitePresentation_of_projective R G.C1
  (Module.FinitePresentation.fg_ker_iff (LinearMap.range G.d).mkQ
    (Submodule.mkQ_surjective _)).mp
    (by simpa only [Submodule.ker_mkQ] using Submodule.fg_range G.d)

private theorem finrank_fibre_coker (p : PrimeSpectrum R) :
    Module.finrank p.asIdeal.ResidueField (p.asIdeal.Fiber G.coker) = G.fibreH1 p := by
  let κ := p.asIdeal.ResidueField
  have hr : LinearMap.range (G.d.baseChange κ) =
      LinearMap.range ((LinearMap.range G.d).subtype.baseChange κ) :=
    Submodule.restrictScalars_injective R _ _ (G.d.lTensor_range κ)
  change Module.finrank κ (κ ⊗[R] G.coker) =
    Module.finrank κ ((κ ⊗[R] G.C1) ⧸ LinearMap.range (G.d.baseChange κ))
  rw [hr]
  exact (TensorProduct.AlgebraTensorModule.tensorQuotientEquiv κ R κ
    (LinearMap.range G.d)).finrank_eq

/-- Constant fibre dimension over a reduced ring gives a projective kernel and universal base
change for that kernel. -/
theorem projective_ker_of_isReduced_of_fibreH0_const [IsReduced R] {c : ℕ}
    (h0 : ∀ p : PrimeSpectrum R, G.fibreH0 p = c) :
    Module.Projective R (LinearMap.ker G.d) ∧
      (∀ (A : Type w) [CommRing A] [Algebra R A], Function.Bijective (G.kerBaseChangeHom A)) ∧
      ∀ p : PrimeSpectrum R, Module.finrank p.asIdeal.ResidueField
        (p.asIdeal.ResidueField ⊗[R] LinearMap.ker G.d) = c := by
  have hDim (p : PrimeSpectrum R) :
      G.fibreH1 p = Module.finrank R G.C1 - (Module.finrank R G.C0 - c) := by
    let κ := p.asIdeal.ResidueField
    have : Nontrivial R := (algebraMap R κ).domain_nontrivial
    have : StrongRankCondition R := commRing_strongRankCondition R
    let d := G.d.baseChange κ
    have hKer := LinearMap.finrank_range_add_finrank_ker d
    have hCoker := Submodule.finrank_quotient_add_finrank (LinearMap.range d)
    change Module.finrank κ (LinearMap.range d) + G.fibreH0 p =
      Module.finrank κ (κ ⊗[R] G.C0) at hKer
    change G.fibreH1 p + Module.finrank κ (LinearMap.range d) =
      Module.finrank κ (κ ⊗[R] G.C1) at hCoker
    rw [Module.finrank_baseChange, h0 p] at hKer
    rw [Module.finrank_baseChange] at hCoker
    omega
  have : Module.Projective R G.coker :=
    (Module.projective_iff_isLocallyConstant_finrank_fiber R G.coker).mpr
      (IsLocallyConstant.of_constant _ (fun p q =>
        ((G.finrank_fibre_coker p).trans (hDim p)).trans
          ((G.finrank_fibre_coker q).trans (hDim q)).symm))
  have hbc (A : Type w) [CommRing A] [Algebra R A] : Function.Bijective (G.kerBaseChangeHom A) :=
    TwoChartCech.kerBaseChangeHom_bijective_of_projective_cokernel G.d A
  refine ⟨TwoChartCech.projective_ker_of_projective_cokernel G.d, hbc, fun p => ?_⟩
  have e := LinearEquiv.ofBijective (G.kerBaseChangeHom p.asIdeal.ResidueField)
    (TwoChartCech.kerBaseChangeHom_bijective_of_projective_cokernel G.d p.asIdeal.ResidueField)
  exact e.finrank_eq.trans (h0 p)

end CoherentBaseChange.TwoTermComplex

/-- Projectivity and the kernel base-change comparison descend through a bijective
finite free kernel model over a reduced ring. -/
theorem _root_.TwoChartCech.projective_ker_of_isReduced_of_kerMapBaseChange_bijective
    {R : Type u} [CommRing R] [IsReduced R] {C0 C1 : Type u} [AddCommGroup C0] [Module R C0]
    [AddCommGroup C1] [Module R C1] {d : C0 →ₗ[R] C1}
    (G : CoherentBaseChange.TwoTermComplex.{u, u} R) (ι0 : G.C0 →ₗ[R] C0) (ι1 : G.C1 →ₗ[R] C1)
    (comm : d ∘ₗ ι0 = ι1 ∘ₗ G.d)
    (hG : ∀ (A : Type u) [CommRing A] [Algebra R A],
      Function.Bijective (TwoChartCech.kerMapBaseChange G.d d ι0 ι1 comm A))
    {n : ℕ} (hH0 : ∀ 𝔭 : PrimeSpectrum R, Module.finrank 𝔭.asIdeal.ResidueField
      (LinearMap.ker (d.baseChange 𝔭.asIdeal.ResidueField)) = n) :
    Module.Projective R (LinearMap.ker d) ∧
      (∀ (A : Type u) [CommRing A] [Algebra R A], Function.Bijective
        (TwoChartCech.kerBaseChangeHom d A)) ∧
      ∀ 𝔭 : PrimeSpectrum R, Module.finrank 𝔭.asIdeal.ResidueField
          (𝔭.asIdeal.ResidueField ⊗[R] LinearMap.ker d) = n := by
  have hMap := TwoChartCech.kerMap_bijective_of_baseChange_self G.d d ι0 ι1 comm (hG R)
  let e := LinearEquiv.ofBijective (TwoChartCech.kerMap G.d d ι0 ι1 comm) hMap
  have hModel (p : PrimeSpectrum R) : G.fibreH0 p = n :=
    (LinearEquiv.ofBijective (TwoChartCech.kerMapBaseChange G.d d ι0 ι1 comm p.asIdeal.ResidueField)
      (hG p.asIdeal.ResidueField)).finrank_eq.trans (hH0 p)
  obtain ⟨hproj, hbc, hrank⟩ :=
    CoherentBaseChange.TwoTermComplex.projective_ker_of_isReduced_of_fibreH0_const.{u, u,
      u} G hModel
  refine ⟨Module.Projective.of_equiv e, fun A _ _ => ?_, fun p => ?_⟩
  · exact TwoChartCech.bijective_kerBaseChangeHom_of_transfer G.d d ι0 ι1 comm A
      (hbc A) (hG A) hMap
  · exact (e.baseChange R p.asIdeal.ResidueField _ _).symm.finrank_eq.trans (hrank p)

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.GeometricFiber.FieldSourceClosureComparison
public import Nyll.GaloisCohomology.Topology.FiniteFieldAbelian
public import Nyll.ProCGroups.Abelian.ArithmeticMixedCongr
public import Nyll.ProCGroups.Abelian.FirstQuotientAbelianization
public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.CoverComparison.GeometricBasePoint
public import Nyll.ProCGroups.Topologies.ContinuousMonoidHom

/-!
# Marked mixed maps under the actual separable-closure comparison

The scheme fiber comparison is the extension of points along the specified
field equivalence. Over a finite base its original arithmetic comparison
conjugator is trivial, so its actual first and mixed maps retain the given
marking. Conjugating a supplied mixed map by these maps gives its native
closure version. The first and full arithmetic abelianization squares are
proved on the same original representatives.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open ProCGroups.Abelian ProCGroups.Abelian.MixedAbelianProSigma

namespace AnabelianGeometry.FiniteField

universe u v

section SingleSource

variable (k κ : Type u) [Field k] [Finite k] [Field κ] [Algebra k κ]
  [IsSepClosure k κ]
  {F Ω₀ Ω : Type u} [Field F] [Field Ω₀] [Field Ω]
  [Algebra F Ω₀] [Algebra F Ω]
  [IsSepClosed Ω₀] [IsSepClosed Ω]
  {X : Scheme.{u}} (f : X ⟶ Spec (.of k))
  (p : Spec (.of F) ⟶ X) (eΩ : Ω₀ ≃ₐ[F] Ω)

local notation "π₀" => arithmeticFundamentalGroupHom k κ f (ξ F Ω₀ ≫ p)
local notation "π" => arithmeticFundamentalGroupHom k κ f (ξ F Ω ≫ p)
local notation "T" => fieldSourceClosureGroupEquiv p eΩ

/-- The actual closure comparison preserves the original arithmetic
marking over a finite base, since its proved conjugator lies in an
abelian absolute Galois group. -/
theorem fieldSourceClosureGroupEquiv_arithmetic (g : π₁ᵉᵗ(ξ F Ω₀ ≫ p)) :
    π (T g) = π₀ g := by
  have : IsSepClosed κ := IsSepClosure.sep_closed k
  obtain ⟨d, hd⟩ := ArithmeticIsomorphisms.arithmeticFundamentalGroupHom_fiberIso_conjugate
    k κ f (ξ F Ω₀ ≫ p) (ξ F Ω ≫ p) (fieldSourceClosureFiberIso p eΩ)
  exact (hd g).trans (GaloisCohomology.galois_conjugation_eq_of_finite_base k κ d (π₀ g))

/-- The original geometric subgroups are identified by the actual
field-source closure comparison. -/
theorem fieldSourceClosureGroupEquiv_geometricKernel :
    (π₀).toMonoidHom.ker.map (T).toMulEquiv.toMonoidHom = (π).toMonoidHom.ker := by
  ext g
  constructor
  · rintro ⟨h, hh, rfl⟩
    exact (fieldSourceClosureGroupEquiv_arithmetic k κ f p eΩ h).trans hh
  · intro hg
    refine ⟨(T).symm g, ?_, (T).apply_symm_apply g⟩
    have h := fieldSourceClosureGroupEquiv_arithmetic k κ f p eΩ ((T).symm g)
    rw [(T).apply_symm_apply] at h
    exact h.symm.trans hg

/-- The original mixed quotients under the specified actual
separable-closure equivalence. -/
def fieldSourceClosureMixedEquiv (sigma : Set ℕ) :
    ArithmeticQuotient sigma (π₀).toMonoidHom.ker ≃ₜ*
      ArithmeticQuotient sigma (π).toMonoidHom.ker :=
  arithmeticCongr sigma (π₀).toMonoidHom.ker (π).toMonoidHom.ker T
    (fieldSourceClosureGroupEquiv_geometricKernel k κ f p eΩ)

/-- The mixed comparison retains the original finite-field marking. -/
theorem fieldSourceClosureMixedEquiv_over_base (sigma : Set ℕ)
    (x : ArithmeticQuotient sigma (π₀).toMonoidHom.ker) :
    arithmeticProjection sigma π (fieldSourceClosureMixedEquiv k κ f p eΩ sigma x) =
      arithmeticProjection sigma π₀ x :=
  arithmeticCongr_over_base sigma π₀ π T
    (fieldSourceClosureGroupEquiv_geometricKernel k κ f p eΩ)
    (fieldSourceClosureGroupEquiv_arithmetic k κ f p eΩ) x

end SingleSource

section TwoSources

variable (k κ : Type u) [Field k] [Finite k] [Field κ] [Algebra k κ]
  [IsSepClosure k κ]
  {F₁ F₂ Ω₁₀ Ω₂₀ Ω₁ Ω₂ : Type u}
  [Field F₁] [Field F₂] [Field Ω₁₀] [Field Ω₂₀] [Field Ω₁] [Field Ω₂]
  [Algebra F₁ Ω₁₀] [Algebra F₁ Ω₁] [Algebra F₂ Ω₂₀] [Algebra F₂ Ω₂]
  [IsSepClosed Ω₁₀] [IsSepClosed Ω₂₀] [IsSepClosed Ω₁] [IsSepClosed Ω₂]
  {X₁ X₂ : Scheme.{u}}
  (f₁ : X₁ ⟶ Spec (.of k)) (f₂ : X₂ ⟶ Spec (.of k))
  (p₁ : Spec (.of F₁) ⟶ X₁) (p₂ : Spec (.of F₂) ⟶ X₂)
  (eΩ₁ : Ω₁₀ ≃ₐ[F₁] Ω₁) (eΩ₂ : Ω₂₀ ≃ₐ[F₂] Ω₂)
  (sigma : Set ℕ)

local notation "π₁₀" => arithmeticFundamentalGroupHom k κ f₁ (ξ F₁ Ω₁₀ ≫ p₁)
local notation "π₂₀" => arithmeticFundamentalGroupHom k κ f₂ (ξ F₂ Ω₂₀ ≫ p₂)
local notation "π₁" => arithmeticFundamentalGroupHom k κ f₁ (ξ F₁ Ω₁ ≫ p₁)
local notation "π₂" => arithmeticFundamentalGroupHom k κ f₂ (ξ F₂ Ω₂ ≫ p₂)
local notation "T₁" => fieldSourceClosureGroupEquiv p₁ eΩ₁
local notation "T₂" => fieldSourceClosureGroupEquiv p₂ eΩ₂
local notation "hT₁" => fieldSourceClosureGroupEquiv_geometricKernel k κ f₁ p₁ eΩ₁
local notation "hT₂" => fieldSourceClosureGroupEquiv_geometricKernel k κ f₂ p₂ eΩ₂
local notation "C₁" => fieldSourceClosureMixedEquiv k κ f₁ p₁ eΩ₁ sigma
local notation "C₂" => fieldSourceClosureMixedEquiv k κ f₂ p₂ eΩ₂ sigma
local notation "C₁¹" => arithmeticFirstCongr
  (MonoidHom.ker (ContinuousMonoidHom.toMonoidHom π₁₀))
  (MonoidHom.ker (ContinuousMonoidHom.toMonoidHom π₁)) T₁ hT₁
local notation "C₂¹" => arithmeticFirstCongr
  (MonoidHom.ker (ContinuousMonoidHom.toMonoidHom π₂₀))
  (MonoidHom.ker (ContinuousMonoidHom.toMonoidHom π₂)) T₂ hT₂

variable
  (e : ArithmeticQuotient sigma
      (arithmeticFundamentalGroupHom k κ f₁ (ξ F₁ Ω₁ ≫ p₁)).toMonoidHom.ker ≃ₜ*
    ArithmeticQuotient sigma
      (arithmeticFundamentalGroupHom k κ f₂ (ξ F₂ Ω₂ ≫ p₂)).toMonoidHom.ker)
  (he : ∀ x,
    arithmeticProjection sigma (arithmeticFundamentalGroupHom k κ f₂ (ξ F₂ Ω₂ ≫ p₂))
        (e x) =
      arithmeticProjection sigma (arithmeticFundamentalGroupHom k κ f₁ (ξ F₁ Ω₁ ≫ p₁)) x)

/-- The supplied marked mixed map expressed in the original source
closures, using the specified field equivalences on both sides. -/
def suppliedClosureMarkedEquiv :
    ArithmeticQuotient sigma (π₁₀).toMonoidHom.ker ≃ₜ*
      ArithmeticQuotient sigma (π₂₀).toMonoidHom.ker :=
  (C₁).trans (e.trans (C₂).symm)

local notation "e₀" => suppliedClosureMarkedEquiv k κ f₁ f₂ p₁ p₂ eΩ₁ eΩ₂ sigma e

/-- The full mixed comparison retains the given supplied map exactly. -/
theorem suppliedClosureMarkedEquiv_comparison
    (x : ArithmeticQuotient sigma (π₁₀).toMonoidHom.ker) :
    C₂ (e₀ x) = e (C₁ x) :=
  (C₂).apply_symm_apply (e (C₁ x))

include he in
/-- The rebased map keeps the same original arithmetic labels. -/
theorem suppliedClosureMarkedEquiv_over_base
    (x : ArithmeticQuotient sigma (π₁₀).toMonoidHom.ker) :
    arithmeticProjection sigma π₂₀ (e₀ x) = arithmeticProjection sigma π₁₀ x := by
  calc
    arithmeticProjection sigma π₂₀ (e₀ x) = arithmeticProjection sigma π₂ (C₂ (e₀ x)) :=
      (fieldSourceClosureMixedEquiv_over_base k κ f₂ p₂ eΩ₂ sigma (e₀ x)).symm
    _ = arithmeticProjection sigma π₂ (e (C₁ x)) :=
      congrArg (arithmeticProjection sigma π₂)
        (suppliedClosureMarkedEquiv_comparison k κ f₁ f₂ p₁ p₂ eΩ₁ eΩ₂ sigma e x)
    _ = arithmeticProjection sigma π₁ (C₁ x) := he (C₁ x)
    _ = arithmeticProjection sigma π₁₀ x :=
      fieldSourceClosureMixedEquiv_over_base k κ f₁ p₁ eΩ₁ sigma x

local notation "he₀" => suppliedClosureMarkedEquiv_over_base
  k κ f₁ f₂ p₁ p₂ eΩ₁ eΩ₂ sigma e he

/-- The rebased first map is the original first map under the actual
field-source closure identifications. -/
theorem suppliedClosureMarkedEquiv_first
    (x : ArithmeticFirstQuotient (π₁₀).toMonoidHom.ker) :
    C₂¹ (firstEquivOfMarked sigma π₁₀ π₂₀ e₀ he₀ x) =
      firstEquivOfMarked sigma π₁ π₂ e he (C₁¹ x) := by
  obtain ⟨z, rfl⟩ := firstProjection_surjective (π₁₀).toMonoidHom.ker sigma x
  rw [firstEquivOfMarked_firstProjection]
  calc
    C₂¹ (firstProjection (π₂₀).toMonoidHom.ker sigma (e₀ z)) =
        firstProjection (π₂).toMonoidHom.ker sigma (C₂ (e₀ z)) :=
      (arithmeticCongr_firstProjection sigma (π₂₀).toMonoidHom.ker
        (π₂).toMonoidHom.ker T₂ hT₂ (e₀ z)).symm
    _ = firstProjection (π₂).toMonoidHom.ker sigma (e (C₁ z)) :=
      congrArg (firstProjection (π₂).toMonoidHom.ker sigma)
        (suppliedClosureMarkedEquiv_comparison k κ f₁ f₂ p₁ p₂ eΩ₁ eΩ₂ sigma e z)
    _ = firstEquivOfMarked sigma π₁ π₂ e he
        (firstProjection (π₁).toMonoidHom.ker sigma (C₁ z)) :=
      (firstEquivOfMarked_firstProjection sigma π₁ π₂ e he (C₁ z)).symm
    _ = firstEquivOfMarked sigma π₁ π₂ e he
        (C₁¹ (firstProjection (π₁₀).toMonoidHom.ker sigma z)) :=
      congrArg (firstEquivOfMarked sigma π₁ π₂ e he)
        (arithmeticCongr_firstProjection sigma (π₁₀).toMonoidHom.ker
          (π₁).toMonoidHom.ker T₁ hT₁ z)

/-- The full arithmetic abelian maps used by native ray reconstruction
commute with the same actual closure comparisons. -/
theorem suppliedClosureMarkedEquiv_abelian
    (z : TopologicalAbelianization π₁ᵉᵗ(ξ F₁ Ω₁₀ ≫ p₁)) :
    TopologicalAbelianization.congr T₂
        (arithmeticAbelianEquivOfMarked sigma π₁₀ π₂₀ e₀ he₀ z) =
      arithmeticAbelianEquivOfMarked sigma π₁ π₂ e he
        (TopologicalAbelianization.congr T₁ z) := by
  obtain ⟨g, rfl⟩ := TopologicalAbelianization.surjective_mk π₁ᵉᵗ(ξ F₁ Ω₁₀ ≫ p₁) z
  let f₀ := firstEquivOfMarked sigma π₁₀ π₂₀ e₀ he₀
  obtain ⟨h, hh⟩ := QuotientGroup.mk'_surjective
    (arithmeticFirstKernel (π₂₀).toMonoidHom.ker)
    (f₀ (arithmeticFirstMk (π₁₀).toMonoidHom.ker g))
  have hfirst := suppliedClosureMarkedEquiv_first
    k κ f₁ f₂ p₁ p₂ eΩ₁ eΩ₂ sigma e he
      (arithmeticFirstMk (π₁₀).toMonoidHom.ker g)
  change C₂¹ (f₀ (arithmeticFirstMk (π₁₀).toMonoidHom.ker g)) = _ at hfirst
  have hh' : arithmeticFirstMk (π₂₀).toMonoidHom.ker h =
      f₀ (arithmeticFirstMk (π₁₀).toMonoidHom.ker g) := hh
  have hC₂ := arithmeticFirstCongr_apply_mk
    (π₂₀).toMonoidHom.ker (π₂).toMonoidHom.ker T₂ hT₂ h
  have hC₁ := arithmeticFirstCongr_apply_mk
    (π₁₀).toMonoidHom.ker (π₁).toMonoidHom.ker T₁ hT₁ g
  have hfirstNative : arithmeticFirstMk (π₂).toMonoidHom.ker (T₂ h) =
      firstEquivOfMarked sigma π₁ π₂ e he
        (arithmeticFirstMk (π₁).toMonoidHom.ker (T₁ g)) :=
    hC₂.symm.trans ((congrArg (C₂¹) hh').trans
      (hfirst.trans (congrArg (firstEquivOfMarked sigma π₁ π₂ e he) hC₁)))
  change TopologicalAbelianization.congr T₂
      (arithmeticAbelianEquivOfFirst (π₁₀).toMonoidHom.ker (π₂₀).toMonoidHom.ker f₀
        (TopologicalAbelianization.mk π₁ᵉᵗ(ξ F₁ Ω₁₀ ≫ p₁) g)) =
    arithmeticAbelianEquivOfFirst (π₁).toMonoidHom.ker (π₂).toMonoidHom.ker
      (firstEquivOfMarked sigma π₁ π₂ e he)
      (TopologicalAbelianization.congr T₁
        (TopologicalAbelianization.mk π₁ᵉᵗ(ξ F₁ Ω₁₀ ≫ p₁) g))
  rw [arithmeticAbelianEquivOfFirst_mk_of_first_eq
      (π₁₀).toMonoidHom.ker (π₂₀).toMonoidHom.ker f₀ g h hh.symm,
    TopologicalAbelianization.congr_apply_mk, TopologicalAbelianization.congr_apply_mk]
  exact (arithmeticAbelianEquivOfFirst_mk_of_first_eq
    (π₁).toMonoidHom.ker (π₂).toMonoidHom.ker
    (firstEquivOfMarked sigma π₁ π₂ e he) (T₁ g) (T₂ h) hfirstNative.symm).symm

end TwoSources

end AnabelianGeometry.FiniteField

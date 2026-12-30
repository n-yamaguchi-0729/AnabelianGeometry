/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.Inertia.FirstCoverNormalizationPoints
public import Nyll.ProCGroups.FiniteGroups.Actions.KernelOrbitRestriction
public import Nyll.SchemeTheory.Normalization.SourceIso

/-!
# Original first-cover points under a specified closure equivalence

The actual equivalence of the two function-field closures gives the source
isomorphism of the original normalizations. Its action square is proved by
the normalization universal property, using literal conjugation of field
automorphisms. Passing to the original first kernels retains every original
representative, its center, and the specified first-group comparison.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open ProCGroups ProCGroups.Abelian

namespace EtaleFundamentalGroups.Inertia

universe u v w

variable {X U : Scheme.{u}} [IsIntegral X] [IsIntegral U]
  (j : U ⟶ X) [IsOpenImmersion j]
  {Ω₀ Ω : Type u} [Field Ω₀] [Field Ω]
  [Algebra U.functionField Ω₀] [Algebra U.functionField Ω]
  (e : Ω₀ ≃ₐ[U.functionField] Ω)

theorem genericClosureSource_comp :
    Spec.map (CommRingCat.ofHom e.symm.toRingHom) ≫ U.genericExtensionMorphism Ω =
      U.genericExtensionMorphism Ω₀ := by
  change Spec.map (CommRingCat.ofHom e.symm.toRingHom) ≫
      (Spec.map (CommRingCat.ofHom (algebraMap U.functionField Ω)) ≫
        U.fromSpecStalk (genericPoint U)) = _
  rw [← Category.assoc, ← Spec.map_comp]
  have hcoeff : CommRingCat.ofHom (algebraMap U.functionField Ω) ≫
      CommRingCat.ofHom e.symm.toRingHom =
        CommRingCat.ofHom (algebraMap U.functionField Ω₀) := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro a
    exact e.symm.commutes a
  rw [hcoeff]
  rfl

/-- The original absolute normalizations under the specified actual
function-field closure equivalence. -/
def genericClosureNormalizationIso :
    (U.genericExtensionMorphism Ω₀ ≫ j).normalization ≅
      (U.genericExtensionMorphism Ω ≫ j).normalization :=
  Scheme.Hom.normalizationSourceIso
    (U.genericExtensionMorphism Ω₀ ≫ j) (U.genericExtensionMorphism Ω ≫ j)
    (Scheme.Spec.mapIso e.symm.toRingEquiv.toCommRingCatIso.op)
    ((Category.assoc _ _ _).symm.trans
      (congrArg (fun s => s ≫ j) (genericClosureSource_comp e)))

omit [IsIntegral X] in
/-- The closure comparison preserves the literal original center. -/
@[reassoc]
theorem genericClosureNormalizationIso_base :
    (genericClosureNormalizationIso j e).hom ≫
        (U.genericExtensionMorphism Ω ≫ j).fromNormalization =
      (U.genericExtensionMorphism Ω₀ ≫ j).fromNormalization :=
  Scheme.Hom.normalizationSourceIso_hom_fromNormalization _ _ _ _

omit [IsIntegral X] in
/-- The closure comparison retains its original source coefficient map. -/
@[reassoc]
theorem toNormalization_genericClosureNormalizationIso :
    (U.genericExtensionMorphism Ω₀ ≫ j).toNormalization ≫
        (genericClosureNormalizationIso j e).hom =
      Spec.map (CommRingCat.ofHom e.symm.toRingHom) ≫
        (U.genericExtensionMorphism Ω ≫ j).toNormalization :=
  Scheme.Hom.toNormalization_normalizationSourceIso_hom _ _ _ _

omit [IsIntegral X] in
/-- The actual normalization action is transported by literal conjugation
under the given closure equivalence. -/
theorem genericClosureNormalizationIso_action
    (σ : Gal(Ω₀/U.functionField))
    (z : (U.genericExtensionMorphism Ω₀ ≫ j).normalization) :
    let _ := openGenericNormalizationPointAction j Ω₀
    let _ := openGenericNormalizationPointAction j Ω
    (genericClosureNormalizationIso j e).hom (σ • z) =
      AlgEquiv.autCongr e σ • (genericClosureNormalizationIso j e).hom z := by
  intro action₀ action
  let f₀ := U.genericExtensionMorphism Ω₀ ≫ j
  let f := U.genericExtensionMorphism Ω ≫ j
  let τ := AlgEquiv.autCongr e σ
  have hsource : Spec.map (CommRingCat.ofHom (σ⁻¹).toRingHom) ≫
      Spec.map (CommRingCat.ofHom e.symm.toRingHom) =
        Spec.map (CommRingCat.ofHom e.symm.toRingHom) ≫
          Spec.map (CommRingCat.ofHom (τ⁻¹).toRingHom) := by
    rw [← Spec.map_comp, ← Spec.map_comp]
    congr 1
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro a
    change σ⁻¹ (e.symm a) = e.symm (τ⁻¹ a)
    have hinv : τ⁻¹ = AlgEquiv.autCongr e σ⁻¹ := (map_inv (AlgEquiv.autCongr e) σ).symm
    rw [hinv]
    change σ⁻¹ (e.symm a) = e.symm (e (σ⁻¹ (e.symm a)))
    rw [e.symm_apply_apply]
  have hsquare : openGenericNormalizationEndomorphism j Ω₀ σ⁻¹ ≫
      (genericClosureNormalizationIso j e).hom =
        (genericClosureNormalizationIso j e).hom ≫
          openGenericNormalizationEndomorphism j Ω τ⁻¹ := by
    dsimp only [openGenericNormalizationEndomorphism]
    apply Scheme.Hom.normalization.hom_ext f₀ _ _ f.fromNormalization
    · have hleft : f₀.toNormalization ≫
          (openGenericNormalizationEndomorphism j Ω₀ σ⁻¹ ≫
            (genericClosureNormalizationIso j e).hom) =
          (Spec.map (CommRingCat.ofHom (σ⁻¹).toRingHom) ≫
            Spec.map (CommRingCat.ofHom e.symm.toRingHom)) ≫ f.toNormalization := by
        dsimp only [openGenericNormalizationEndomorphism]
        rw [← Category.assoc, Scheme.Hom.toNormalization_normalizationSourceMap,
          Category.assoc, toNormalization_genericClosureNormalizationIso]
        exact (Category.assoc _ _ _).symm
      have hright : f₀.toNormalization ≫
          ((genericClosureNormalizationIso j e).hom ≫
            openGenericNormalizationEndomorphism j Ω τ⁻¹) =
          (Spec.map (CommRingCat.ofHom e.symm.toRingHom) ≫
            Spec.map (CommRingCat.ofHom (τ⁻¹).toRingHom)) ≫ f.toNormalization := by
        dsimp only [openGenericNormalizationEndomorphism]
        rw [← Category.assoc, toNormalization_genericClosureNormalizationIso,
          Category.assoc, Scheme.Hom.toNormalization_normalizationSourceMap]
        exact (Category.assoc _ _ _).symm
      exact hleft.trans ((congrArg (fun r => r ≫ f.toNormalization) hsource).trans hright.symm)
    · rw [Category.assoc, genericClosureNormalizationIso_base,
        Scheme.Hom.normalizationSourceMap_fromNormalization]
    · rw [Category.assoc, Scheme.Hom.normalizationSourceMap_fromNormalization,
        genericClosureNormalizationIso_base]
  exact congrArg (fun a => a z) hsquare

variable [IsNormalIntegral U]
  [IsSepClosure U.functionField Ω₀] [IsSepClosure U.functionField Ω]
  [IsSepClosed Ω₀] [IsSepClosed Ω]
  {Γ₀ : Type v} [Group Γ₀] [TopologicalSpace Γ₀]
  {Γ : Type w} [Group Γ] [TopologicalSpace Γ]
  (π₀ : π₁ᵉᵗ(U.genericExtensionMorphism Ω₀) →ₜ* Γ₀)
  (π : π₁ᵉᵗ(U.genericExtensionMorphism Ω) →ₜ* Γ)
  (a : ArithmeticFirstQuotient π₀.toMonoidHom.ker ≃*
    ArithmeticFirstQuotient π.toMonoidHom.ker)
  (ha : ∀ σ : Gal(Ω₀/U.functionField),
    a (firstNormalizationGaloisMap Ω₀ π₀ σ) =
      firstNormalizationGaloisMap Ω π (AlgEquiv.autCongr e σ))

include ha in
omit [IsNormalIntegral U] [IsSepClosed Ω₀] [IsSepClosed Ω] in
theorem closureFirst_comp (τ : Gal(Ω/U.functionField)) :
    firstNormalizationGaloisMap Ω₀ π₀ ((AlgEquiv.autCongr e).symm τ) =
      a.symm (firstNormalizationGaloisMap Ω π τ) := by
  apply a.injective
  rw [ha, (AlgEquiv.autCongr e).apply_symm_apply, a.apply_symm_apply]

/-- A separable-closure isomorphism identifies the points of the two normalizations. -/
def closureNormalizationPointEquiv :
    (U.genericExtensionMorphism Ω₀ ≫ j).normalization ≃
      (U.genericExtensionMorphism Ω ≫ j).normalization where
  toFun := (genericClosureNormalizationIso j e).hom
  invFun := (genericClosureNormalizationIso j e).inv
  left_inv z := congrArg (fun f => f z) (genericClosureNormalizationIso j e).hom_inv_id
  right_inv z := congrArg (fun f => f z) (genericClosureNormalizationIso j e).inv_hom_id

omit [IsIntegral X] [IsNormalIntegral U] [IsSepClosure U.functionField Ω₀]
  [IsSepClosure U.functionField Ω]
  [IsSepClosed Ω₀] [IsSepClosed Ω] in
theorem closureNormalizationPointEquiv_action
    (τ : Gal(Ω/U.functionField))
    (z : (U.genericExtensionMorphism Ω₀ ≫ j).normalization) :
    let _ := openGenericNormalizationPointAction j Ω₀
    let _ := openGenericNormalizationPointAction j Ω
    closureNormalizationPointEquiv j e ((AlgEquiv.autCongr e).symm τ • z) =
      τ • closureNormalizationPointEquiv j e z := by
  intro action₀ action
  have h := genericClosureNormalizationIso_action j e ((AlgEquiv.autCongr e).symm τ) z
  rw [(AlgEquiv.autCongr e).apply_symm_apply] at h
  exact h

/-- The actual first-cover point equivalence induced by the given closure
equivalence and its literal first-group square. -/
def firstCoverClosureEquiv :
    FirstCoverNormalizationPoint j Ω₀ π₀ ≃ FirstCoverNormalizationPoint j Ω π :=
  let _ := openGenericNormalizationPointAction j Ω₀
  let _ := openGenericNormalizationPointAction j Ω
  kernelOrbitRestrictionEquiv
    (firstNormalizationGaloisMap Ω₀ π₀) (firstNormalizationGaloisMap Ω π)
    (AlgEquiv.autCongr e).symm.toMonoidHom a.symm.toMonoidHom
    (closureFirst_comp e π₀ π a ha) a.symm.injective
    (fun σ _ => ⟨AlgEquiv.autCongr e σ, (AlgEquiv.autCongr e).symm_apply_apply σ⟩)
    (closureNormalizationPointEquiv j e) (closureNormalizationPointEquiv_action j e)

omit [IsIntegral X] [IsNormalIntegral U] [IsSepClosed Ω₀] [IsSepClosed Ω] in
/-- The quotient comparison retains the actual normalization source map
on each original representative. -/
theorem firstCoverClosureEquiv_mk
    (z : (U.genericExtensionMorphism Ω₀ ≫ j).normalization) :
    firstCoverClosureEquiv j e π₀ π a ha (firstCoverNormalizationPointMk j Ω₀ π₀ z) =
      firstCoverNormalizationPointMk j Ω π ((genericClosureNormalizationIso j e).hom z) := rfl

omit [IsIntegral X] [IsNormalIntegral U] [IsSepClosed Ω₀] [IsSepClosed Ω] in
/-- The original center is unchanged by the actual closure comparison. -/
theorem firstCoverClosureEquiv_base (x : FirstCoverNormalizationPoint j Ω₀ π₀) :
    firstCoverNormalizationBase j Ω π (firstCoverClosureEquiv j e π₀ π a ha x) =
      firstCoverNormalizationBase j Ω₀ π₀ x := by
  obtain ⟨z, rfl⟩ := Quotient.exists_rep x
  change (U.genericExtensionMorphism Ω ≫ j).fromNormalization
      ((genericClosureNormalizationIso j e).hom z) =
    (U.genericExtensionMorphism Ω₀ ≫ j).fromNormalization z
  exact congrArg (fun f => f z) (genericClosureNormalizationIso_base j e)

omit [IsIntegral X] in
/-- The original first action is transported through the same given
first-group equivalence. -/
theorem firstCoverClosureEquiv_smul
    (g : ArithmeticFirstQuotient π₀.toMonoidHom.ker)
    (x : FirstCoverNormalizationPoint j Ω₀ π₀) :
    firstCoverClosureEquiv j e π₀ π a ha (g • x) =
      a g • firstCoverClosureEquiv j e π₀ π a ha x := by
  let _ := openGenericNormalizationPointAction j Ω₀
  let _ := openGenericNormalizationPointAction j Ω
  have h := kernelOrbitRestrictionEquiv_smul
    (firstNormalizationGaloisMap Ω₀ π₀) (firstNormalizationGaloisMap Ω π)
    (AlgEquiv.autCongr e).symm.toMonoidHom a.symm.toMonoidHom
    (closureFirst_comp e π₀ π a ha) a.symm.injective
    (fun σ _ => ⟨AlgEquiv.autCongr e σ, (AlgEquiv.autCongr e).symm_apply_apply σ⟩)
    (closureNormalizationPointEquiv j e) (closureNormalizationPointEquiv_action j e)
    (firstNormalizationGaloisMap_surjective Ω₀ π₀)
    (firstNormalizationGaloisMap_surjective Ω π) (a g) x
  have h' : firstCoverClosureEquiv j e π₀ π a ha (a.symm (a g) • x) =
      a g • firstCoverClosureEquiv j e π₀ π a ha x := h
  exact (congrArg (fun t => firstCoverClosureEquiv j e π₀ π a ha (t • x))
    (a.symm_apply_apply g)).symm.trans h'

end EtaleFundamentalGroups.Inertia

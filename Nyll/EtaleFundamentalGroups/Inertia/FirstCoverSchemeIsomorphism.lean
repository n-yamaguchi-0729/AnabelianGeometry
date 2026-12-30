/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.GeometricFiber.FieldIsomorphismSource
public import Nyll.EtaleFundamentalGroups.Inertia.FirstCoverNormalizationPoints
public import Nyll.ProCGroups.FiniteGroups.Actions.KernelOrbitRestriction
public import Nyll.SchemeTheory.Normalization.IntegralTarget
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.RayClass.FieldIsomorphismRayNaturality

/-!
# Actual first-cover points under the original scheme isomorphism

The original isomorphisms of the compactification and its open, together
with their literal generic-field square, identify the actual absolute
normalizations. The normalization universal property proves compatibility
with native Galois conjugation. Passing to the original first kernels
retains the original centers and full decomposition subgroups.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale TopologicalSpace
open ProCGroups ProCGroups.Abelian

namespace EtaleFundamentalGroups.Inertia

variable {X₁ X₂ U₁ U₂ : Scheme}
  [IsIntegral U₁] [IsIntegral U₂]
  (j₁ : U₁ ⟶ X₁) (j₂ : U₂ ⟶ X₂)
  (u : U₁ ≅ U₂) (v : X₁ ≅ X₂) (hu : u.hom ≫ j₂ = j₁ ≫ v.hom)
  (Φ : U₁.functionField ≃+* U₂.functionField)
  (hsource : U₁.fromSpecStalk (genericPoint U₁) ≫ u.hom =
    Spec.map (CommRingCat.ofHom Φ.symm.toRingHom) ≫
      U₂.fromSpecStalk (genericPoint U₂))
  (a : SeparableClosure U₁.functionField ≃+* SeparableClosure U₂.functionField)
  (ha : ∀ x : U₁.functionField,
    a (algebraMap U₁.functionField (SeparableClosure U₁.functionField) x) =
      algebraMap U₂.functionField (SeparableClosure U₂.functionField) (Φ x))

local notation "F₁" => U₁.functionField
local notation "F₂" => U₂.functionField
local notation "Ω₁" => SeparableClosure F₁
local notation "Ω₂" => SeparableClosure F₂
local notation "p₁" => U₁.fromSpecStalk (genericPoint U₁)
local notation "p₂" => U₂.fromSpecStalk (genericPoint U₂)
local notation "s₁" => U₁.genericExtensionMorphism Ω₁
local notation "s₂" => U₂.genericExtensionMorphism Ω₂
local notation "f₁" => s₁ ≫ j₁
local notation "f₂" => s₂ ≫ j₂

local instance : QuasiCompact (U₁.genericExtensionMorphism
    (SeparableClosure U₁.functionField) ≫ j₁) :=
  quasiCompact_of_noetherianSpace_source _

local instance : QuasiCompact (U₂.genericExtensionMorphism
    (SeparableClosure U₂.functionField) ≫ j₂) :=
  quasiCompact_of_noetherianSpace_source _

local instance : QuasiSeparated (f₁) := QuasiSeparated.of_quasiSeparatedSpace _
local instance : QuasiSeparated (f₂) := QuasiSeparated.of_quasiSeparatedSpace _

local notation "R" => FunctionField.nativeFieldIsoGaloisEquiv Φ a ha

include hu hsource ha in
/-- The original closure comparison commutes with the compactification isomorphism. -/
theorem schemeIsoNormalization_source :
    Spec.map (CommRingCat.ofHom a.symm.toRingHom) ≫ f₂ = f₁ ≫ v.hom := by
  have hcoeff : CommRingCat.ofHom (algebraMap F₂ Ω₂) ≫
      CommRingCat.ofHom a.symm.toRingHom =
        CommRingCat.ofHom Φ.symm.toRingHom ≫
          CommRingCat.ofHom (algebraMap F₁ Ω₁) := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro x
    change a.symm (algebraMap F₂ Ω₂ x) = algebraMap F₁ Ω₁ (Φ.symm x)
    apply a.injective
    rw [a.apply_symm_apply, ha, Φ.apply_symm_apply]
  have hgeneric : Spec.map (CommRingCat.ofHom a.symm.toRingHom) ≫ s₂ =
      s₁ ≫ u.hom := by
    change Spec.map (CommRingCat.ofHom a.symm.toRingHom) ≫
        (Spec.map (CommRingCat.ofHom (algebraMap F₂ Ω₂)) ≫ p₂) =
      (Spec.map (CommRingCat.ofHom (algebraMap F₁ Ω₁)) ≫ p₁) ≫ u.hom
    rw [Category.assoc, hsource, ← Category.assoc, ← Category.assoc]
    rw [← Spec.map_comp, hcoeff, Spec.map_comp]
  calc
    Spec.map (CommRingCat.ofHom a.symm.toRingHom) ≫ f₂ =
        (Spec.map (CommRingCat.ofHom a.symm.toRingHom) ≫ s₂) ≫ j₂ :=
      (Category.assoc _ _ _).symm
    _ = (s₁ ≫ u.hom) ≫ j₂ := congrArg (fun q => q ≫ j₂) hgeneric
    _ = s₁ ≫ (u.hom ≫ j₂) := Category.assoc _ _ _
    _ = s₁ ≫ (j₁ ≫ v.hom) := congrArg (fun q => s₁ ≫ q) hu
    _ = f₁ ≫ v.hom := (Category.assoc _ _ _).symm

include hu hsource ha in
/-- The original source square for the actual closure spectrum isomorphism. -/
theorem schemeIsoNormalization_sourceIso :
    (Scheme.Spec.mapIso a.symm.toCommRingCatIso.op).hom ≫ f₂ = f₁ ≫ v.hom := by
  have hspec : (Scheme.Spec.mapIso a.symm.toCommRingCatIso.op).hom =
      Spec.map (CommRingCat.ofHom a.symm.toRingHom) := rfl
  exact (congrArg (fun q => q ≫ f₂) hspec).trans
    (schemeIsoNormalization_source j₁ j₂ u v hu Φ hsource a ha)

/-- The absolute normalization isomorphism obtained from the original
target isomorphism and the actual closure spectrum isomorphism. -/
def schemeIsoGenericNormalizationIso : (f₁).normalization ≅ (f₂).normalization :=
  (Scheme.Hom.normalizationIntegralTargetIso f₁ v.hom).symm ≪≫
    Scheme.Hom.normalizationSourceIso (f₁ ≫ v.hom) f₂
      (Scheme.Spec.mapIso a.symm.toCommRingCatIso.op)
      (schemeIsoNormalization_sourceIso j₁ j₂ u v hu Φ hsource a ha)

/-- The actual normalization map lies over the specified original
compactification isomorphism. -/
@[reassoc]
theorem schemeIsoGenericNormalizationIso_base :
    (schemeIsoGenericNormalizationIso j₁ j₂ u v hu Φ hsource a ha).hom ≫
        (f₂).fromNormalization = (f₁).fromNormalization ≫ v.hom := by
  change (Scheme.Hom.normalizationIntegralTargetInv f₁ v.hom ≫
    (Scheme.Hom.normalizationSourceIso (f₁ ≫ v.hom) f₂
      (Scheme.Spec.mapIso a.symm.toCommRingCatIso.op)
      (schemeIsoNormalization_sourceIso j₁ j₂ u v hu Φ hsource a ha)).hom) ≫
        (f₂).fromNormalization = _
  rw [Category.assoc, Scheme.Hom.normalizationSourceIso_hom_fromNormalization,
    Scheme.Hom.normalizationIntegralTargetInv_fromNormalization]

/-- The normalization comparison retains the original closure map. -/
@[reassoc]
theorem toNormalization_schemeIsoGenericNormalizationIso :
    (f₁).toNormalization ≫
        (schemeIsoGenericNormalizationIso j₁ j₂ u v hu Φ hsource a ha).hom =
      Spec.map (CommRingCat.ofHom a.symm.toRingHom) ≫ (f₂).toNormalization := by
  change (f₁).toNormalization ≫
    (Scheme.Hom.normalizationIntegralTargetInv f₁ v.hom ≫
      (Scheme.Hom.normalizationSourceIso (f₁ ≫ v.hom) f₂
        (Scheme.Spec.mapIso a.symm.toCommRingCatIso.op)
        (schemeIsoNormalization_sourceIso j₁ j₂ u v hu Φ hsource a ha)).hom) = _
  rw [← Category.assoc, Scheme.Hom.toNormalization_normalizationIntegralTargetInv,
    Scheme.Hom.toNormalization_normalizationSourceIso_hom]
  have hspec : (Scheme.Spec.mapIso a.symm.toCommRingCatIso.op).hom =
      Spec.map (CommRingCat.ofHom a.symm.toRingHom) := rfl
  exact congrArg (fun q => q ≫ (f₂).toNormalization) hspec

variable [IsOpenImmersion j₁] [IsOpenImmersion j₂]

/-- The actual normalization points transform by the native Galois
conjugation of the same closure extension. -/
theorem schemeIsoGenericNormalizationIso_action
    (σ : Gal(Ω₁/F₁)) (z : (f₁).normalization) :
    let action₁ : MulAction Gal(Ω₁/F₁) (f₁).normalization :=
      openGenericNormalizationPointAction j₁ Ω₁
    let action₂ : MulAction Gal(Ω₂/F₂) (f₂).normalization :=
      openGenericNormalizationPointAction j₂ Ω₂
    (schemeIsoGenericNormalizationIso j₁ j₂ u v hu Φ hsource a ha).hom
        (action₁.toSMul.smul σ z) =
      action₂.toSMul.smul (R σ)
        ((schemeIsoGenericNormalizationIso j₁ j₂ u v hu Φ hsource a ha).hom z) := by
  intro action₁ action₂
  let E := schemeIsoGenericNormalizationIso j₁ j₂ u v hu Φ hsource a ha
  let δ := R σ
  have hcoefficient : Spec.map (CommRingCat.ofHom (σ⁻¹).toRingHom) ≫
      Spec.map (CommRingCat.ofHom a.symm.toRingHom) =
        Spec.map (CommRingCat.ofHom a.symm.toRingHom) ≫
          Spec.map (CommRingCat.ofHom (δ⁻¹).toRingHom) := by
    rw [← Spec.map_comp, ← Spec.map_comp]
    congr 1
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro x
    change σ⁻¹ (a.symm x) = a.symm (δ⁻¹ x)
    have hinv : δ⁻¹ = R σ⁻¹ := (map_inv R σ).symm
    rw [hinv, FunctionField.nativeFieldIsoGaloisEquiv_apply, a.symm_apply_apply]
  have hsquare : openGenericNormalizationEndomorphism j₁ Ω₁ σ⁻¹ ≫ E.hom =
      E.hom ≫ openGenericNormalizationEndomorphism j₂ Ω₂ δ⁻¹ := by
    have hEbase : E.hom ≫ ((f₂).fromNormalization ≫ v.inv) = (f₁).fromNormalization := by
      rw [← Category.assoc, schemeIsoGenericNormalizationIso_base,
        Category.assoc, v.hom_inv_id, Category.comp_id]
    have htarget : openGenericNormalizationEndomorphism j₂ Ω₂ δ⁻¹ ≫
        ((f₂).fromNormalization ≫ v.inv) = (f₂).fromNormalization ≫ v.inv := by
      dsimp only [openGenericNormalizationEndomorphism]
      rw [← Category.assoc, Scheme.Hom.normalizationSourceMap_fromNormalization]
    dsimp only [openGenericNormalizationEndomorphism] at htarget ⊢
    apply Scheme.Hom.normalization.hom_ext f₁ _ _ ((f₂).fromNormalization ≫ v.inv)
    · have hleft : (f₁).toNormalization ≫
          (openGenericNormalizationEndomorphism j₁ Ω₁ σ⁻¹ ≫ E.hom) =
          (Spec.map (CommRingCat.ofHom (σ⁻¹).toRingHom) ≫
            Spec.map (CommRingCat.ofHom a.symm.toRingHom)) ≫ (f₂).toNormalization := by
        dsimp only [openGenericNormalizationEndomorphism]
        rw [← Category.assoc, Scheme.Hom.toNormalization_normalizationSourceMap,
          Category.assoc, toNormalization_schemeIsoGenericNormalizationIso]
        exact (Category.assoc _ _ _).symm
      have hright : (f₁).toNormalization ≫
          (E.hom ≫ openGenericNormalizationEndomorphism j₂ Ω₂ δ⁻¹) =
          (Spec.map (CommRingCat.ofHom a.symm.toRingHom) ≫
            Spec.map (CommRingCat.ofHom (δ⁻¹).toRingHom)) ≫ (f₂).toNormalization := by
        dsimp only [openGenericNormalizationEndomorphism]
        rw [← Category.assoc, toNormalization_schemeIsoGenericNormalizationIso,
          Category.assoc, Scheme.Hom.toNormalization_normalizationSourceMap]
        exact (Category.assoc _ _ _).symm
      exact hleft.trans
        ((congrArg (fun q => q ≫ (f₂).toNormalization) hcoefficient).trans hright.symm)
    · rw [Category.assoc, hEbase,
        Scheme.Hom.normalizationSourceMap_fromNormalization]
    · rw [Category.assoc, htarget, hEbase]
  exact congrArg (fun q => q z) hsquare

/-- The actual topological-point equivalence of the original absolute normalizations. -/
def schemeIsoNormalizationPointEquiv : (f₁).normalization ≃ (f₂).normalization where
  toFun := (schemeIsoGenericNormalizationIso j₁ j₂ u v hu Φ hsource a ha).hom
  invFun := (schemeIsoGenericNormalizationIso j₁ j₂ u v hu Φ hsource a ha).inv
  left_inv z := congrArg (fun q => q z)
    (schemeIsoGenericNormalizationIso j₁ j₂ u v hu Φ hsource a ha).hom_inv_id
  right_inv z := congrArg (fun q => q z)
    (schemeIsoGenericNormalizationIso j₁ j₂ u v hu Φ hsource a ha).inv_hom_id

/-- The actual normalization-point equivalence intertwines the original native actions. -/
theorem schemeIsoNormalizationPointEquiv_action
    (δ : Gal(Ω₂/F₂)) (z : (f₁).normalization) :
    let action₁ : MulAction Gal(Ω₁/F₁) (f₁).normalization :=
      openGenericNormalizationPointAction j₁ Ω₁
    let action₂ : MulAction Gal(Ω₂/F₂) (f₂).normalization :=
      openGenericNormalizationPointAction j₂ Ω₂
    schemeIsoNormalizationPointEquiv j₁ j₂ u v hu Φ hsource a ha
        (action₁.toSMul.smul ((R).symm δ) z) =
      action₂.toSMul.smul δ
        (schemeIsoNormalizationPointEquiv j₁ j₂ u v hu Φ hsource a ha z) := by
  intro action₁ action₂
  have h :
      (schemeIsoGenericNormalizationIso j₁ j₂ u v hu Φ hsource a ha).hom
          (action₁.toSMul.smul ((R).symm δ) z) =
        action₂.toSMul.smul (R ((R).symm δ))
          ((schemeIsoGenericNormalizationIso j₁ j₂ u v hu Φ hsource a ha).hom z) :=
    schemeIsoGenericNormalizationIso_action j₁ j₂ u v hu Φ hsource a ha ((R).symm δ) z
  exact h.trans (congrArg
    (fun τ : Gal(Ω₂/F₂) => action₂.toSMul.smul τ
      ((schemeIsoGenericNormalizationIso j₁ j₂ u v hu Φ hsource a ha).hom z))
    ((R).apply_symm_apply δ))

variable {Γ₁ Γ₂ : Type} [Group Γ₁] [Group Γ₂]
  [TopologicalSpace Γ₁] [TopologicalSpace Γ₂]
  (π₁ : π₁ᵉᵗ(U₁.genericExtensionMorphism (SeparableClosure U₁.functionField)) →ₜ* Γ₁)
  (π₂ : π₁ᵉᵗ(U₂.genericExtensionMorphism (SeparableClosure U₂.functionField)) →ₜ* Γ₂)
  (e : ArithmeticFirstQuotient π₁.toMonoidHom.ker ≃*
    ArithmeticFirstQuotient π₂.toMonoidHom.ker)
  (he : ∀ σ : Gal(SeparableClosure U₁.functionField/U₁.functionField),
    e (firstNormalizationGaloisMap (SeparableClosure U₁.functionField) π₁ σ) =
      firstNormalizationGaloisMap (SeparableClosure U₂.functionField) π₂
        (FunctionField.nativeFieldIsoGaloisEquiv Φ a ha σ))

include he in
/-- The original first-Galois square also computes the inverse native closure map. -/
theorem schemeIsoFirst_comp (δ : Gal(Ω₂/F₂)) :
    firstNormalizationGaloisMap Ω₁ π₁ ((R).symm δ) =
      e.symm (firstNormalizationGaloisMap Ω₂ π₂ δ) := by
  apply e.injective
  rw [he, (R).apply_symm_apply, e.apply_symm_apply]

/-- The actual first-cover point equivalence associated to the original
scheme isomorphism and the induced first-Galois square. -/
def firstCoverSchemeIsoEquiv :
    FirstCoverNormalizationPoint j₁ Ω₁ π₁ ≃ FirstCoverNormalizationPoint j₂ Ω₂ π₂ :=
  let _ := openGenericNormalizationPointAction j₁ Ω₁
  let _ := openGenericNormalizationPointAction j₂ Ω₂
  kernelOrbitRestrictionEquiv
    (firstNormalizationGaloisMap Ω₁ π₁) (firstNormalizationGaloisMap Ω₂ π₂)
    (R).symm.toMonoidHom e.symm.toMonoidHom
    (schemeIsoFirst_comp Φ a ha π₁ π₂ e he) e.symm.injective
    (fun σ _ => ⟨R σ, (R).symm_apply_apply σ⟩)
    (schemeIsoNormalizationPointEquiv j₁ j₂ u v hu Φ hsource a ha)
    (schemeIsoNormalizationPointEquiv_action j₁ j₂ u v hu Φ hsource a ha)

/-- Every original normalization representative is transported by the
actual scheme normalization isomorphism. -/
theorem firstCoverSchemeIsoEquiv_mk (z : (f₁).normalization) :
    firstCoverSchemeIsoEquiv j₁ j₂ u v hu Φ hsource a ha π₁ π₂ e he
        (firstCoverNormalizationPointMk j₁ Ω₁ π₁ z) =
      firstCoverNormalizationPointMk j₂ Ω₂ π₂
        ((schemeIsoGenericNormalizationIso j₁ j₂ u v hu Φ hsource a ha).hom z) := rfl

/-- Centers follow the original compactification isomorphism. -/
theorem firstCoverSchemeIsoEquiv_base (x : FirstCoverNormalizationPoint j₁ Ω₁ π₁) :
    firstCoverNormalizationBase j₂ Ω₂ π₂
        (firstCoverSchemeIsoEquiv j₁ j₂ u v hu Φ hsource a ha π₁ π₂ e he x) =
      v.hom (firstCoverNormalizationBase j₁ Ω₁ π₁ x) := by
  have hrepresentative : ∃ z : (f₁).normalization,
      firstCoverNormalizationPointMk j₁ Ω₁ π₁ z = x :=
    Quotient.exists_rep x
  obtain ⟨z, rfl⟩ := hrepresentative
  rw [firstCoverSchemeIsoEquiv_mk, firstCoverNormalizationBase_mk,
    firstCoverNormalizationBase_mk]
  exact congrArg (fun q => q z)
    (schemeIsoGenericNormalizationIso_base j₁ j₂ u v hu Φ hsource a ha)

variable [IsNormalIntegral U₁] [IsNormalIntegral U₂]

/-- The same full first map acts on the actual transported points. -/
theorem firstCoverSchemeIsoEquiv_smul
    (g : ArithmeticFirstQuotient π₁.toMonoidHom.ker)
    (x : FirstCoverNormalizationPoint j₁ Ω₁ π₁) :
    let action₁ : MulAction (ArithmeticFirstQuotient π₁.toMonoidHom.ker)
        (FirstCoverNormalizationPoint j₁ Ω₁ π₁) :=
      firstCoverNormalizationPointAction j₁ Ω₁ π₁
    let action₂ : MulAction (ArithmeticFirstQuotient π₂.toMonoidHom.ker)
        (FirstCoverNormalizationPoint j₂ Ω₂ π₂) :=
      firstCoverNormalizationPointAction j₂ Ω₂ π₂
    firstCoverSchemeIsoEquiv j₁ j₂ u v hu Φ hsource a ha π₁ π₂ e he
        (action₁.toSMul.smul g x) =
      action₂.toSMul.smul (e g) (firstCoverSchemeIsoEquiv j₁ j₂ u v hu Φ hsource a ha
        π₁ π₂ e he x) := by
  intro action₁ action₂
  let _ := openGenericNormalizationPointAction j₁ Ω₁
  let _ := openGenericNormalizationPointAction j₂ Ω₂
  let E := firstCoverSchemeIsoEquiv j₁ j₂ u v hu Φ hsource a ha π₁ π₂ e he
  have hraw := kernelOrbitRestrictionEquiv_smul
    (firstNormalizationGaloisMap Ω₁ π₁) (firstNormalizationGaloisMap Ω₂ π₂)
    (R).symm.toMonoidHom e.symm.toMonoidHom
    (schemeIsoFirst_comp Φ a ha π₁ π₂ e he) e.symm.injective
    (fun σ _ => ⟨R σ, (R).symm_apply_apply σ⟩)
    (schemeIsoNormalizationPointEquiv j₁ j₂ u v hu Φ hsource a ha)
    (schemeIsoNormalizationPointEquiv_action j₁ j₂ u v hu Φ hsource a ha)
    (firstNormalizationGaloisMap_surjective Ω₁ π₁)
    (firstNormalizationGaloisMap_surjective Ω₂ π₂) (e g) x
  have hcancel : e.symm.toMonoidHom (e g) = g := e.symm_apply_apply g
  have hnative : E (action₁.toSMul.smul (e.symm.toMonoidHom (e g)) x) =
      action₂.toSMul.smul (e g) (E x) := hraw
  exact (congrArg
    (fun b : ArithmeticFirstQuotient π₁.toMonoidHom.ker => E (action₁.toSMul.smul b x))
    hcancel).symm.trans hnative

/-- Actual full decomposition groups are carried to the full
stabilizers of the transported points, including all inertia. -/
theorem firstCoverSchemeIsoEquiv_decomposition
    (x : FirstCoverNormalizationPoint j₁ Ω₁ π₁) :
    (MulAction.stabilizer (ArithmeticFirstQuotient π₁.toMonoidHom.ker) x).map
        e.toMonoidHom =
      MulAction.stabilizer (ArithmeticFirstQuotient π₂.toMonoidHom.ker)
        (firstCoverSchemeIsoEquiv j₁ j₂ u v hu Φ hsource a ha π₁ π₂ e he x) := by
  let E := firstCoverSchemeIsoEquiv j₁ j₂ u v hu Φ hsource a ha π₁ π₂ e he
  let action₁ : MulAction (ArithmeticFirstQuotient π₁.toMonoidHom.ker)
      (FirstCoverNormalizationPoint j₁ Ω₁ π₁) :=
    firstCoverNormalizationPointAction j₁ Ω₁ π₁
  let action₂ : MulAction (ArithmeticFirstQuotient π₂.toMonoidHom.ker)
      (FirstCoverNormalizationPoint j₂ Ω₂ π₂) :=
    firstCoverNormalizationPointAction j₂ Ω₂ π₂
  have hE := firstCoverSchemeIsoEquiv_smul j₁ j₂ u v hu Φ hsource a ha π₁ π₂ e he
  apply Subgroup.ext
  intro g
  constructor
  · rintro ⟨b, hb, rfl⟩
    change action₂.toSMul.smul (e b) (E x) = E x
    have hbx : action₁.toSMul.smul b x = x := hb
    exact (hE b x).symm.trans (congrArg E hbx)
  · intro hg
    refine ⟨e.symm g, ?_, e.apply_symm_apply g⟩
    change action₁.toSMul.smul (e.symm g) x = x
    apply E.injective
    have hgy : action₂.toSMul.smul g (E x) = E x := hg
    exact (hE (e.symm g) x).trans
      ((congrArg (fun q : ArithmeticFirstQuotient π₂.toMonoidHom.ker =>
        action₂.toSMul.smul q (E x)) (e.apply_symm_apply g)).trans hgy)

end EtaleFundamentalGroups.Inertia

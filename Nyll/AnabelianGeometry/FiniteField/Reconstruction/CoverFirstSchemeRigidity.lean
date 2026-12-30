/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.CoverFirstDescent
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.FirstQuotientSchemeRigidity
public import Nyll.GaloisCohomology.Topology.FiniteFieldAbelian
public import Nyll.GaloisCohomology.Topology.FieldIsomorphismClosure
public import Nyll.AlgebraicCurves.Models.SemilinearFunctionFieldIso
public import Nyll.SchemeTheory.FunctionFields.GenericFieldSourceNaturality
public import Nyll.SchemeTheory.FunctionFields.OpenImmersion
public import Nyll.SchemeTheory.LocalGeometry.IntegralSmooth
public import Nyll.SchemeTheory.LocalGeometry.SmoothStalks
public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import Nyll.EtaleFundamentalGroups.GeometricFiber.FieldIsomorphismSource
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.MarkedSchemeAbelianComparison
public import Mathlib.Basic.Finite.Defs
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.RayClass.FieldIsomorphismRayNaturality

/-!
# A cover reconstruction descends to the fixed base reconstruction

The native first realization of an actual cover isomorphism extends across
its actual descended square to the original base first map. First-quotient
scheme rigidity then identifies that descended isomorphism with the fixed
base reconstruction. Its scalar automorphism, native first map, geometric
coefficient embedding and Frobenius fixed-vanishing inputs are constructed;
no equality of independently reconstructed base maps is assumed.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open AlgebraicGeometry.SmoothProperCurve AlgebraicCurve
open EtaleFundamentalGroups.Inertia ProCGroups.Abelian
open CategoryTheory.PreGaloisCategory

namespace AnabelianGeometry.FiniteField

variable (k κ : Type) [Field k] [Finite k] [Field κ]
  [Algebra k κ] [IsSepClosure k κ] [IsAlgClosure k κ] [IsSepClosed κ] [IsAlgClosed κ]
  {X₁ X₂ U₁ U₂ : Scheme}
  [IsIntegral X₁] [IsIntegral X₂] [IsNormalIntegral X₂]
  [IsIntegral U₁] [IsNormalIntegral U₁]
  [IsAffine U₂] [IsIntegral U₂] [IsNormalIntegral U₂]
  (c₁ : X₁ ⟶ Spec (.of k)) (c₂ : X₂ ⟶ Spec (.of k))
  [IsProper c₁] [SmoothOfRelativeDimension 1 c₁]
  [IsProper c₂] [SmoothOfRelativeDimension 1 c₂] [GeometricallyIntegral c₂]
  (j₁ : U₁ ⟶ X₁) (j₂ : U₂ ⟶ X₂)
  [IsOpenImmersion j₁] [IsOpenImmersion j₂]
  [GeometricallyConnected (j₁ ≫ c₁)] [GeometricallyConnected (j₂ ≫ c₂)]

local notation "F₁" => U₁.functionField
local notation "F₂" => U₂.functionField
local notation "Ω₁" => SeparableClosure F₁
local notation "Ω₂" => SeparableClosure F₂
local notation "p₁" => U₁.fromSpecStalk (genericPoint U₁)
local notation "p₂" => U₂.fromSpecStalk (genericPoint U₂)
local notation "x₁" => U₁.genericExtensionMorphism Ω₁
local notation "x₂" => U₂.genericExtensionMorphism Ω₂
local notation "π₁" => arithmeticFundamentalGroupHom k κ (j₁ ≫ c₁) x₁
local notation "π₂" => arithmeticFundamentalGroupHom k κ (j₂ ≫ c₂) x₂
local notation "P₁" => ArithmeticFirstQuotient (MonoidHom.ker (ContinuousMonoidHom.toMonoidHom π₁))
local notation "P₂" => ArithmeticFirstQuotient (MonoidHom.ker (ContinuousMonoidHom.toMonoidHom π₂))

/-- A native generic field source is dominant. -/
theorem coverFirstGenericDominant (U : Scheme) [IsIntegral U] :
    IsDominant (U.fromSpecStalk (genericPoint U)) :=
  AlgebraicGeometry.isDominant_fromSpecStalk_genericPoint U

attribute [local instance] AlgebraicGeometry.isDominant_fromSpecStalk_genericPoint

variable (u₁ u₂ : U₁ ≅ U₂) (v₁ v₂ : X₁ ≅ X₂)
  (hu₁ : u₁.hom ≫ j₂ = j₁ ≫ v₁.hom) (hu₂ : u₂.hom ≫ j₂ = j₁ ≫ v₂.hom)
  (Φ Ψ : (U₁.functionField) ≃+* (U₂.functionField))
  (hsource₁ : (U₁.fromSpecStalk (genericPoint U₁)) ≫ u₁.hom = Spec.map (CommRingCat.ofHom
    Φ.symm.toRingHom) ≫ (U₂.fromSpecStalk (genericPoint U₂)))
  (hsource₂ : (U₁.fromSpecStalk (genericPoint U₁)) ≫ u₂.hom = Spec.map (CommRingCat.ofHom
    Ψ.symm.toRingHom) ≫ (U₂.fromSpecStalk (genericPoint U₂)))
  (a b : (SeparableClosure (U₁.functionField)) ≃+* (SeparableClosure (U₂.functionField)))
  (ha : ∀ z, a (algebraMap (U₁.functionField) (SeparableClosure (U₁.functionField)) z) = algebraMap
    (U₂.functionField) (SeparableClosure (U₂.functionField)) (Φ z))
  (hb : ∀ z, b (algebraMap (U₁.functionField) (SeparableClosure (U₁.functionField)) z) = algebraMap
    (U₂.functionField) (SeparableClosure (U₂.functionField)) (Ψ z))
  (e₁ e₂ : (ArithmeticFirstQuotient (MonoidHom.ker (ContinuousMonoidHom.toMonoidHom
    (arithmeticFundamentalGroupHom k κ (j₁ ≫ c₁) (U₁.genericExtensionMorphism (SeparableClosure
    (U₁.functionField))))))) ≃* (ArithmeticFirstQuotient (MonoidHom.ker
    (ContinuousMonoidHom.toMonoidHom (arithmeticFundamentalGroupHom k κ (j₂ ≫ c₂)
    (U₂.genericExtensionMorphism (SeparableClosure (U₂.functionField))))))))
  (he₁ : ∀ σ : Gal((SeparableClosure (U₁.functionField))/(U₁.functionField)), e₁
    (firstNormalizationGaloisMap (SeparableClosure (U₁.functionField))
    (arithmeticFundamentalGroupHom k κ (j₁ ≫ c₁) (U₁.genericExtensionMorphism (SeparableClosure
    (U₁.functionField)))) σ) =
    firstNormalizationGaloisMap (SeparableClosure (U₂.functionField)) (arithmeticFundamentalGroupHom
      k κ (j₂ ≫ c₂) (U₂.genericExtensionMorphism (SeparableClosure (U₂.functionField))))
      (FunctionField.nativeFieldIsoGaloisEquiv Φ a ha σ))
  (he₂ : ∀ σ : Gal((SeparableClosure (U₁.functionField))/(U₁.functionField)), e₂
    (firstNormalizationGaloisMap (SeparableClosure (U₁.functionField))
    (arithmeticFundamentalGroupHom k κ (j₁ ≫ c₁) (U₁.genericExtensionMorphism (SeparableClosure
    (U₁.functionField)))) σ) =
    firstNormalizationGaloisMap (SeparableClosure (U₂.functionField)) (arithmeticFundamentalGroupHom
      k κ (j₂ ≫ c₂) (U₂.genericExtensionMorphism (SeparableClosure (U₂.functionField))))
      (FunctionField.nativeFieldIsoGaloisEquiv Ψ b hb σ))
  (hhyperbolic : 0 < 2 * (SmoothProperCurve.geometricGenus k c₂ : ℤ) - 2 +
    (Nat.card (GeometricBoundaryPoint k κ c₂ j₂) : ℤ))

include hu₁ hu₂ hsource₁ hsource₂ ha hb he₁ he₂ hhyperbolic

/-- A reconstructed cover with its original full-group labels descends to
one fixed first-realizing base isomorphism. The only realization premise is
upstairs, as supplied by mixed reconstruction; its compatibility with the
fixed base is proved from the actual scheme square and affine rigidity. -/
theorem schemeIso_eq_of_descended_cover_first_realization
    (e : π₁ᵉᵗ(x₁) →ₜ* π₁ᵉᵗ(x₂)) (he : ∀ z, π₂ (e z) = π₁ z)
    (d₁ : P₂) (hfixed : ∀ z : π₁ᵉᵗ(x₁), e₁ (arithmeticFirstMk (π₁).toMonoidHom.ker z) =
      d₁ * arithmeticFirstMk (π₂).toMonoidHom.ker (e z) * d₁⁻¹)
    {ΩA ΩB : Type} [Field ΩA] [Field ΩB] [IsSepClosed ΩA] [IsSepClosed ΩB]
    (A : FiniteEtale U₁) (B : FiniteEtale U₂)
    (x : Spec (.of ΩA) ⟶ A.left) (y : Spec (.of ΩB) ⟶ B.left)
    (sA : fiber (x ≫ A.hom) ≅ fiber x₁) (sB : fiber (y ≫ B.hom) ≅ fiber x₂)
    (f : A.left ≅ B.left) (hsquare : A.hom ≫ u₂.hom = f.hom ≫ B.hom)
    (tf : pullback f.hom ⋙ fiber x ≅ fiber y)
    (r : π₁ᵉᵗ(x) →ₜ* π₁ᵉᵗ(y))
    (hr : ∀ z, autHomOfCompIso (pullback B.hom) (pullbackFiberIso B.hom y ≪≫ sB) (r z) =
      e (autHomOfCompIso (pullback A.hom) (pullbackFiberIso A.hom x ≪≫ sA) z))
    (dC : ArithmeticFirstQuotient
      ((π₂).comp
        (autHomOfCompIso (pullback B.hom) (pullbackFiberIso B.hom y ≪≫ sB))).toMonoidHom.ker)
    (hcover : ∀ z : π₁ᵉᵗ(x),
      arithmeticFirstMk
          ((π₂).comp
            (autHomOfCompIso (pullback B.hom) (pullbackFiberIso B.hom y ≪≫ sB))).toMonoidHom.ker
          (autHomOfCompIso (pullback f.hom) tf z) =
        dC * arithmeticFirstMk
          ((π₂).comp
            (autHomOfCompIso (pullback B.hom) (pullbackFiberIso B.hom y ≪≫ sB))).toMonoidHom.ker
          (r z) * dC⁻¹) :
    let _ : Algebra k F₁ := (baseToFunctionField (j₁ ≫ c₁)).toAlgebra
    let _ : Algebra k F₂ := (baseToFunctionField (j₂ ≫ c₂)).toAlgebra
    ∀ [Algebra (RatFunc k) F₁] [IsScalarTower k (RatFunc k) F₁] [FunctionField k F₁],
      u₁ = u₂ ∧ v₁ = v₂ := by
  intro baseAlgebra₁ baseAlgebra₂ rationalAlgebra rationalTower functionField
  obtain ⟨τ, hτ⟩ := GaloisCohomology.exists_finiteBaseAutomorphism_of_ringEquiv k Ψ
  let T := schemeIsoFieldSourceGroupEquiv Ψ b hb p₁ p₂ u₂ hsource₂
  let tI := schemeIsoFieldSourceFiberIso Ψ b hb p₁ p₂ u₂ hsource₂
  have hI (z : π₁ᵉᵗ(x₁)) : π₂ (autHomOfCompIso (pullback u₂.hom) tI z) = π₁ z := by
    have groupCoordinate := schemeIsoFieldSourceGroupEquiv_eq_autHom
      Ψ b hb p₁ p₂ u₂ hsource₂ z
    have arithmeticCoordinate := schemeIsoFieldSourceGroupEquiv_over_base
      Ψ b hb p₁ p₂ u₂ hsource₂ k κ (j₁ ≫ c₁) (j₂ ≫ c₂)
      (fromSpecStalk_genericPoint_comp_base (j₁ ≫ c₁))
      (fromSpecStalk_genericPoint_comp_base (j₂ ≫ c₂)) τ hτ z
    exact (congrArg (fun g : π₁ᵉᵗ(x₂) => (π₂) g) groupCoordinate).symm.trans
      arithmeticCoordinate
  let E₂ := schemeIsoFieldSourceFirstEquiv Ψ b hb p₁ p₂ u₂ hsource₂
    k κ (j₁ ≫ c₁) (j₂ ≫ c₂)
    (fromSpecStalk_genericPoint_comp_base (j₁ ≫ c₁))
    (fromSpecStalk_genericPoint_comp_base (j₂ ≫ c₂)) τ hτ
  have hE₂ : e₂ = E₂.toMulEquiv := by
    apply MulEquiv.ext
    intro z
    obtain ⟨σ, rfl⟩ := firstNormalizationGaloisMap_surjective (U := U₁) Ω₁ π₁ z
    exact (he₂ σ).trans
      (schemeIsoFirstNormalizationGaloisMap k κ c₁ c₂ j₁ j₂ Ψ τ hτ u₂ hsource₂ b hb σ).symm
  have : SmoothOfRelativeDimension 1 (j₂ ≫ c₂) := smoothOfRelativeDimension_comp 0 1 j₂ c₂
  have : Smooth (j₂ ≫ c₂) := SmoothOfRelativeDimension.smooth 1 (j₂ ≫ c₂)
  let base := specMap k κ
  let Y := Limits.pullback base (j₂ ≫ c₂)
  have hConn : ConnectedSpace Y := GeometricallyConnected.geometrically_connectedSpace base
    (Limits.pullback.snd base (j₂ ≫ c₂)) (Limits.pullback.fst base (j₂ ≫ c₂))
    (IsPullback.of_hasPullback base (j₂ ≫ c₂)).flip
  have : Nonempty Y := hConn.toNonempty
  have : IsIntegral Y :=
    isIntegral_of_smooth_of_preconnectedSpace (Limits.pullback.fst base (j₂ ≫ c₂))
  have : IsAffine Y := isAffine_of_isAffineHom (Limits.pullback.snd base (j₂ ≫ c₂))
  have : IsIntegrallyClosed Γ(Spec (.of κ), ⊤) := IsIntegrallyClosed.of_equiv
    (Scheme.ΓSpecIso (.of κ)).symm.commRingCatIsoToRingEquiv
  have : IsNormalIntegral Y := IsNormalIntegral.of_stalks Y
    (fun z => (Smooth.isDomain_and_isIntegrallyClosed_stalk
      (Limits.pullback.fst base (j₂ ≫ c₂)) z).2)
  have : Fact (ringChar k).Prime := ⟨CharP.char_is_prime k (ringChar k)⟩
  have : CharP κ (ringChar k) :=
    charP_of_injective_algebraMap (algebraMap k κ).injective (ringChar k)
  let : Algebra k Ω₂ := ((algebraMap F₂ Ω₂).comp (algebraMap k F₂)).toAlgebra
  have : IsScalarTower k F₂ Ω₂ := IsScalarTower.of_algebraMap_eq' rfl
  let α : κ →ₐ[k] Ω₂ := IsSepClosed.lift (K := k) (L := κ) (M := Ω₂)
  let : Algebra κ Ω₂ := α.toRingHom.toAlgebra
  have : IsScalarTower k κ Ω₂ := IsScalarTower.of_algebraMap_eq fun z => (α.commutes z).symm
  obtain ⟨d₂, hd₂⟩ := exists_descended_first_realization_of_cover c₂ j₂ (ringChar k) F₂ Ω₂ p₂
    (fromSpecStalk_genericPoint_comp_base (j₂ ≫ c₂)) (j₁ ≫ c₁) x₁
    A B x y sA sB f u₂ hsquare tf tI e he hI r hr dC hcover
  let descendedConjugator : P₂ := d₂
  apply schemeIso_eq_of_first_inner_without_scalar_assumptions k κ c₁ c₂ j₁ j₂
    u₁ u₂ v₁ v₂ hu₁ hu₂ Φ Ψ hsource₁ hsource₂ a b ha hb e₁ e₂ he₁ he₂ hhyperbolic
    (descendedConjugator * d₁⁻¹)
  intro z
  obtain ⟨w, rfl⟩ := QuotientGroup.mk'_surjective (arithmeticFirstKernel (π₁).toMonoidHom.ker) z
  have hsecond : e₂ (arithmeticFirstMk (π₁).toMonoidHom.ker w) =
      descendedConjugator * arithmeticFirstMk (π₂).toMonoidHom.ker (e w) *
        descendedConjugator⁻¹ := by
    have firstRepresentative := schemeIsoFieldSourceFirstEquiv_mk
      Ψ b hb p₁ p₂ u₂ hsource₂ k κ (j₁ ≫ c₁) (j₂ ≫ c₂)
      (fromSpecStalk_genericPoint_comp_base (j₁ ≫ c₁))
      (fromSpecStalk_genericPoint_comp_base (j₂ ≫ c₂)) τ hτ w
    have groupCoordinate :
        T w = autHomOfCompIso (pullback u₂.hom) tI w :=
      schemeIsoFieldSourceGroupEquiv_eq_autHom Ψ b hb p₁ p₂ u₂ hsource₂ w
    have equivCoordinate := congrArg
      (fun firstEquiv : P₁ ≃* P₂ => firstEquiv (arithmeticFirstMk (π₁).toMonoidHom.ker w)) hE₂
    exact equivCoordinate.trans (firstRepresentative.trans
      ((congrArg (arithmeticFirstMk (π₂).toMonoidHom.ker) groupCoordinate).trans (hd₂ w)))
  have fixedCoordinate := congrArg
    (fun value : P₂ =>
      (descendedConjugator * d₁⁻¹) * value * (descendedConjugator * d₁⁻¹)⁻¹)
    (hfixed w)
  refine hsecond.trans (Eq.trans ?_ fixedCoordinate.symm)
  group

omit hu₂ hsource₂ hb he₂ in
/-- Compare an actual descended cover isomorphism with the fixed base
reconstruction, constructing the descended compactification, function-field
map, separable-closure extension and native first map internally. Thus the
cover need only supply its actual square and native first realization; no
comparison data for the descended base is supplied independently. -/
theorem schemeIso_eq_fixed_of_cover_first_realization
    (e : π₁ᵉᵗ(x₁) →ₜ* π₁ᵉᵗ(x₂)) (he : ∀ z, π₂ (e z) = π₁ z)
    (d₁ : P₂) (hfixed : ∀ z : π₁ᵉᵗ(x₁), e₁ (arithmeticFirstMk (π₁).toMonoidHom.ker z) =
      d₁ * arithmeticFirstMk (π₂).toMonoidHom.ker (e z) * d₁⁻¹)
    {ΩA ΩB : Type} [Field ΩA] [Field ΩB] [IsSepClosed ΩA] [IsSepClosed ΩB]
    (A : FiniteEtale U₁) (B : FiniteEtale U₂)
    (x : Spec (.of ΩA) ⟶ A.left) (y : Spec (.of ΩB) ⟶ B.left)
    (sA : fiber (x ≫ A.hom) ≅ fiber x₁) (sB : fiber (y ≫ B.hom) ≅ fiber x₂)
    (f : A.left ≅ B.left) (hsquare : A.hom ≫ u₂.hom = f.hom ≫ B.hom)
    (tf : pullback f.hom ⋙ fiber x ≅ fiber y)
    (r : π₁ᵉᵗ(x) →ₜ* π₁ᵉᵗ(y))
    (hr : ∀ z, autHomOfCompIso (pullback B.hom) (pullbackFiberIso B.hom y ≪≫ sB) (r z) =
      e (autHomOfCompIso (pullback A.hom) (pullbackFiberIso A.hom x ≪≫ sA) z))
    (dC : ArithmeticFirstQuotient
      ((π₂).comp
        (autHomOfCompIso (pullback B.hom) (pullbackFiberIso B.hom y ≪≫ sB))).toMonoidHom.ker)
    (hcover : ∀ z : π₁ᵉᵗ(x),
      arithmeticFirstMk
          ((π₂).comp
            (autHomOfCompIso (pullback B.hom) (pullbackFiberIso B.hom y ≪≫ sB))).toMonoidHom.ker
          (autHomOfCompIso (pullback f.hom) tf z) =
        dC * arithmeticFirstMk
          ((π₂).comp
            (autHomOfCompIso (pullback B.hom) (pullbackFiberIso B.hom y ≪≫ sB))).toMonoidHom.ker
          (r z) * dC⁻¹) :
    let _ : Algebra k F₁ := (baseToFunctionField (j₁ ≫ c₁)).toAlgebra
    let _ : Algebra k F₂ := (baseToFunctionField (j₂ ≫ c₂)).toAlgebra
    ∀ [Algebra (RatFunc k) F₁] [IsScalarTower k (RatFunc k) F₁] [FunctionField k F₁],
      u₁ = u₂ := by
  intro baseAlgebra₁ baseAlgebra₂ rationalAlgebra rationalTower functionField
  obtain ⟨v, hv⟩ := Scheme.exists_compactificationIso_of_finite_base c₁ c₂ j₁ j₂ u₂
  let Ψ : F₁ ≃+* F₂ := u₂.hom.functionFieldRingEquivOfIsOpenImmersion.symm
  have hsource : p₁ ≫ u₂.hom = Spec.map (CommRingCat.ofHom Ψ.symm.toRingHom) ≫ p₂ :=
    (EtaleFundamentalGroups.Spec_functionFieldMap_fromSpecStalk u₂.hom
      (Scheme.Hom.denseRange_of_isOpenImmersion u₂.hom)).symm
  let b := GaloisCohomology.nativeFieldIsoClosureEquiv Ψ
  have hb := GaloisCohomology.nativeFieldIsoClosureEquiv_algebraMap Ψ
  obtain ⟨τ, hτ⟩ := GaloisCohomology.exists_finiteBaseAutomorphism_of_ringEquiv k Ψ
  let E₂ := schemeIsoFieldSourceFirstEquiv Ψ b hb p₁ p₂ u₂ hsource
    k κ (j₁ ≫ c₁) (j₂ ≫ c₂)
    (fromSpecStalk_genericPoint_comp_base (j₁ ≫ c₁))
    (fromSpecStalk_genericPoint_comp_base (j₂ ≫ c₂)) τ hτ
  have hE₂ (σ : Gal(Ω₁/F₁)) : E₂ (firstNormalizationGaloisMap Ω₁ π₁ σ) =
      firstNormalizationGaloisMap Ω₂ π₂ (FunctionField.nativeFieldIsoGaloisEquiv Ψ b hb σ) := by
    exact schemeIsoFirstNormalizationGaloisMap
      k κ c₁ c₂ j₁ j₂ Ψ τ hτ u₂ hsource b hb σ
  exact (schemeIso_eq_of_descended_cover_first_realization k κ c₁ c₂ j₁ j₂
    u₁ u₂ v₁ v hu₁ hv.symm Φ Ψ hsource₁ hsource a b ha hb e₁ E₂.toMulEquiv he₁ hE₂
    hhyperbolic e he d₁ hfixed A B x y sA sB f hsquare tf r hr dC hcover).1

end AnabelianGeometry.FiniteField

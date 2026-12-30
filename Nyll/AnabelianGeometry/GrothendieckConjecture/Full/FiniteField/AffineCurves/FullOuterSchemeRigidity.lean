/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.OuterIsomorphisms.FullOuterSchemeIsomorphism
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.FirstQuotientSchemeRigidity
public import Nyll.AlgebraicCurves.Models.SemilinearFunctionFieldIso
public import Nyll.AlgebraicCurves.Models.Construction.GenericSourceFieldPresentation
public import Nyll.GaloisCohomology.Topology.FieldIsomorphismClosure
public import Nyll.GaloisCohomology.Topology.FiniteFieldAbelian
public import Nyll.SchemeTheory.FunctionFields.GenericFieldSourceNaturality
public import Nyll.SchemeTheory.FunctionFields.OpenImmersion
public import Nyll.SchemeTheory.FunctionFields.StructureMorphism
public import Nyll.EtaleFundamentalGroups.GeometricFiber.FieldIsomorphismSource
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.MarkedSchemeAbelianComparison
public import Nyll.EtaleFundamentalGroups.GeometricFiber.ArithmeticFieldExtensionConjugacy
public import Nyll.EtaleFundamentalGroups.Inertia.GenericGaloisMapComparison

public import Nyll.AlgebraicCurves.Models.Construction.SmoothOpenCompactification
public import Nyll.AnabelianGeometry.FiniteField.ConstantCovers.ConstantCoverHyperbolicity
public import Nyll.SchemeTheory.LocalGeometry.SmoothGenericNormal
public import StacksFrontier.AlgebraicGeometry.Variety.GeometricIrreducibleComponents.ConnectedComponents
public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import Mathlib.Algebra.Group.Hom.Defs
public import Batteries.Logic
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.RayClass.FieldIsomorphismRayNaturality

/-!
# Faithfulness of the full outer fundamental-group map over finite fields

Every actual open-curve isomorphism supplies its own proper extension, native
function-field map, separable-closure extension and first-quotient comparison.
The full outer class determines that first map up to full conjugation. Closed-center
rigidity therefore identifies the original scheme isomorphisms, without requiring
linearity over the finite base or a prescribed first realization.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.PreGaloisCategory AlgebraicGeometry
open AlgebraicGeometry.FiniteEtale AlgebraicGeometry.SmoothProperCurve AlgebraicCurve
open EtaleFundamentalGroups.Inertia ProCGroups.Abelian
open AnabelianGeometry.ArithmeticIsomorphisms

namespace AnabelianGeometry.FiniteField

variable (k κ : Type) [Field k] [Finite k] [Field κ]
  [Algebra k κ] [IsSepClosure k κ] [IsSepClosed κ] [IsAlgClosed κ]
  {X₁ X₂ U₁ U₂ : Scheme}
  [IsIntegral X₁] [IsIntegral X₂] [IsNormalIntegral X₂]
  [IsIntegral U₁] [IsNormalIntegral U₁]
  [IsAffine U₂] [IsIntegral U₂] [IsNormalIntegral U₂]
  (c₁ : X₁ ⟶ Spec (.of k)) (c₂ : X₂ ⟶ Spec (.of k))
  [IsProper c₁] [SmoothOfRelativeDimension 1 c₁]
  [IsProper c₂] [SmoothOfRelativeDimension 1 c₂] [GeometricallyIntegral c₂]
  (j₁ : U₁ ⟶ X₁) (j₂ : U₂ ⟶ X₂)
  [IsOpenImmersion j₁] [IsOpenImmersion j₂] [GeometricallyConnected (j₂ ≫ c₂)]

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

omit [IsSepClosed κ] [IsNormalIntegral X₂] [IsAffine U₂] [IsNormalIntegral U₂]
  [GeometricallyIntegral c₂] [GeometricallyConnected (j₂ ≫ c₂)] in
/-- An actual open-curve isomorphism supplies its compactification and native
first comparison. No proper extension, generic-field map, closure extension,
or first-quotient realization is an input. -/
theorem exists_schemeIso_native_first_comparison (I : U₁ ≅ U₂) :
    ∃ (v : X₁ ≅ X₂) (Φ : F₁ ≃+* F₂)
      (hsource : p₁ ≫ I.hom = Spec.map (CommRingCat.ofHom Φ.symm.toRingHom) ≫ p₂)
      (a : Ω₁ ≃+* Ω₂)
      (ha : ∀ z, a (algebraMap F₁ Ω₁ z) = algebraMap F₂ Ω₂ (Φ z))
      (E : P₁ ≃* P₂),
      I.hom ≫ j₂ = j₁ ≫ v.hom ∧
      (∀ σ : Gal(Ω₁/F₁), E (firstNormalizationGaloisMap Ω₁ π₁ σ) =
        firstNormalizationGaloisMap Ω₂ π₂ (FunctionField.nativeFieldIsoGaloisEquiv Φ a ha σ)) ∧
      (∀ z : π₁ᵉᵗ(x₁), E (arithmeticFirstMk (π₁).toMonoidHom.ker z) =
        arithmeticFirstMk (π₂).toMonoidHom.ker
          (schemeIsoFieldSourceGroupEquiv Φ a ha p₁ p₂ I hsource z)) ∧
      ∀ z : π₁ᵉᵗ(x₁), π₂ (schemeIsoFieldSourceGroupEquiv Φ a ha p₁ p₂ I hsource z) =
        π₁ z := by
  let baseAlgebra₁ : Algebra k F₁ := (baseToFunctionField (j₁ ≫ c₁)).toAlgebra
  let baseAlgebra₂ : Algebra k F₂ := (baseToFunctionField (j₂ ≫ c₂)).toAlgebra
  have : IsDominant p₁ := AlgebraicGeometry.isDominant_fromSpecStalk_genericPoint U₁
  have : IsDominant p₂ := AlgebraicGeometry.isDominant_fromSpecStalk_genericPoint U₂
  obtain ⟨v, hv⟩ := Scheme.exists_compactificationIso_of_finite_base c₁ c₂ j₁ j₂ I
  let Φ : F₁ ≃+* F₂ := I.hom.functionFieldRingEquivOfIsOpenImmersion.symm
  have hsource : p₁ ≫ I.hom = Spec.map (CommRingCat.ofHom Φ.symm.toRingHom) ≫ p₂ :=
    (EtaleFundamentalGroups.Spec_functionFieldMap_fromSpecStalk I.hom
      (Scheme.Hom.denseRange_of_isOpenImmersion I.hom)).symm
  let a := GaloisCohomology.nativeFieldIsoClosureEquiv Φ
  have ha := GaloisCohomology.nativeFieldIsoClosureEquiv_algebraMap Φ
  obtain ⟨τ, hτ⟩ := GaloisCohomology.exists_finiteBaseAutomorphism_of_ringEquiv k Φ
  let E := schemeIsoFieldSourceFirstEquiv Φ a ha p₁ p₂ I hsource
    k κ (j₁ ≫ c₁) (j₂ ≫ c₂)
    (fromSpecStalk_genericPoint_comp_base (j₁ ≫ c₁))
    (fromSpecStalk_genericPoint_comp_base (j₂ ≫ c₂)) τ hτ
  refine ⟨v, Φ, hsource, a, ha, E.toMulEquiv, hv.symm, ?_, ?_, ?_⟩
  · intro σ
    exact schemeIsoFirstNormalizationGaloisMap
      k κ c₁ c₂ j₁ j₂ Φ τ hτ I hsource a ha σ
  · exact schemeIsoFieldSourceFirstEquiv_mk Φ a ha p₁ p₂ I hsource
      k κ (j₁ ≫ c₁) (j₂ ≫ c₂)
      (fromSpecStalk_genericPoint_comp_base (j₁ ≫ c₁))
      (fromSpecStalk_genericPoint_comp_base (j₂ ≫ c₂)) τ hτ
  · exact schemeIsoFieldSourceGroupEquiv_over_base Φ a ha p₁ p₂ I hsource
      k κ (j₁ ≫ c₁) (j₂ ≫ c₂)
      (fromSpecStalk_genericPoint_comp_base (j₁ ≫ c₁))
      (fromSpecStalk_genericPoint_comp_base (j₂ ≫ c₂)) τ hτ

omit [IsNormalIntegral U₁] [IsAffine U₂] [IsNormalIntegral U₂] in
/-- The actual native field-source representative computes the canonical full
outer class of the original scheme isomorphism. -/
theorem fullOuter_ofSchemeIso_eq_native (I : U₁ ≅ U₂) (Φ : F₁ ≃+* F₂)
    (hsource : p₁ ≫ I.hom = Spec.map (CommRingCat.ofHom Φ.symm.toRingHom) ≫ p₂)
    (a : Ω₁ ≃+* Ω₂)
    (ha : ∀ z, a (algebraMap F₁ Ω₁ z) = algebraMap F₂ Ω₂ (Φ z)) :
    FullOuterEquiv.ofSchemeIso x₁ x₂ I =
      FullOuterEquiv.mk (schemeIsoFieldSourceGroupEquiv Φ a ha p₁ p₂ I hsource) := by
  apply (FullOuterEquiv.ofSchemeIso_eq_mk_iff x₁ x₂ I
    (schemeIsoFieldSourceFiberIso Φ a ha p₁ p₂ I hsource) _).2
  refine ⟨1, fun g => ?_⟩
  simp only [one_mul, inv_one, mul_one]
  exact (schemeIsoFieldSourceGroupEquiv_eq_autHom Φ a ha p₁ p₂ I hsource g).symm

include c₁ j₁ in
/-- For affine hyperbolic curves over a finite field, the actual full outer
fundamental-group map is injective on scheme isomorphisms. The geometric points
are arbitrary; no arithmetic marking, coefficient linearity, first realization,
or compactification comparison for either isomorphism is assumed. -/
theorem fullOuter_ofSchemeIso_injective
    (hhyperbolic : 0 < 2 * (SmoothProperCurve.geometricGenus k c₂ : ℤ) - 2 +
      (Nat.card (GeometricBoundaryPoint k κ c₂ j₂) : ℤ))
    {Ω Ω' : Type} [Field Ω] [Field Ω'] [IsSepClosed Ω] [IsSepClosed Ω']
    (x : Spec (.of Ω) ⟶ U₁) (y : Spec (.of Ω') ⟶ U₂) :
    Function.Injective (FullOuterEquiv.ofSchemeIso x y) := by
  let baseAlgebra₁ : Algebra k F₁ := (baseToFunctionField (j₁ ≫ c₁)).toAlgebra
  let baseAlgebra₂ : Algebra k F₂ := (baseToFunctionField (j₂ ≫ c₂)).toAlgebra
  intro I J h
  let : Fintype k := Fintype.ofFinite k
  have hn : FullOuterEquiv.ofSchemeIso x₁ x₂ I = FullOuterEquiv.ofSchemeIso x₁ x₂ J := by
    have hchange (u : U₁ ≅ U₂) : FullOuterEquiv.ofSchemeIso x₁ x₂ u =
        OuterEquiv.trans (FullOuterEquiv.ofSchemeIso x₁ x (Iso.refl U₁))
          (OuterEquiv.trans (FullOuterEquiv.ofSchemeIso x y u)
            (FullOuterEquiv.ofSchemeIso y x₂ (Iso.refl U₂))) := by
      have hleft := FullOuterEquiv.ofSchemeIso_trans x₁ x x₂ (Iso.refl U₁) u
      have hright := FullOuterEquiv.ofSchemeIso_trans x y x₂ u (Iso.refl U₂)
      rw [Iso.refl_trans] at hleft
      rw [Iso.trans_refl] at hright
      exact hleft.trans (congrArg
        (OuterEquiv.trans (FullOuterEquiv.ofSchemeIso x₁ x (Iso.refl U₁))) hright)
    rw [hchange I, hchange J, h]
  obtain ⟨vI, ΦI, hsourceI, aI, haI, EI, hcompI, hnativeI, hmkI, _hmarkI⟩ :=
    exists_schemeIso_native_first_comparison k κ c₁ c₂ j₁ j₂ I
  obtain ⟨vJ, ΦJ, hsourceJ, aJ, haJ, EJ, hcompJ, hnativeJ, hmkJ, _hmarkJ⟩ :=
    exists_schemeIso_native_first_comparison k κ c₁ c₂ j₁ j₂ J
  rw [fullOuter_ofSchemeIso_eq_native I ΦI hsourceI aI haI,
    fullOuter_ofSchemeIso_eq_native J ΦJ hsourceJ aJ haJ] at hn
  obtain ⟨δ, hδ⟩ := (FullOuterEquiv.mk_eq_mk_iff _ _).mp hn
  have : IsDominant p₁ := AlgebraicGeometry.isDominant_fromSpecStalk_genericPoint U₁
  have : SmoothOfRelativeDimension 1 (j₁ ≫ c₁) :=
    smoothOfRelativeDimension_comp 0 1 j₁ c₁
  let data := CurveModel.genericFieldSourceRatFuncAlgebra (j₁ ≫ c₁) p₁
    (fromSpecStalk_genericPoint_comp_base (j₁ ≫ c₁))
  let : Algebra (RatFunc k) F₁ := data.val
  have : IsScalarTower k (RatFunc k) F₁ := data.property.1
  have : FunctionField k F₁ := data.property.2.1
  apply (schemeIso_eq_of_first_inner_without_scalar_assumptions k κ c₁ c₂ j₁ j₂
    I J vI vJ hcompI hcompJ ΦI ΦJ hsourceI hsourceJ aI aJ haI haJ
    EI EJ hnativeI hnativeJ hhyperbolic
    (arithmeticFirstMk (π₂).toMonoidHom.ker δ) ?_).1
  intro z
  obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective (arithmeticFirstKernel (π₁).toMonoidHom.ker) z
  let targetProjection := arithmeticFirstMk (π₂).toMonoidHom.ker
  have firstRepresentative := hmkI g
  have secondRepresentative := hmkJ g
  have projectedInner := congrArg targetProjection (hδ g)
  let innerConjugator : π₁ᵉᵗ(x₂) := δ
  let firstValue : π₁ᵉᵗ(x₂) :=
    schemeIsoFieldSourceGroupEquiv ΦI aI haI p₁ p₂ I hsourceI g
  have outerProduct :=
    map_mul targetProjection (innerConjugator * firstValue) innerConjugator⁻¹
  have productFactors := congrArg₂ (fun left right : P₂ => left * right)
    (map_mul targetProjection innerConjugator firstValue)
    (map_inv targetProjection innerConjugator)
  have representativeTransport := congrArg
    (fun value : P₂ =>
      targetProjection innerConjugator * value * (targetProjection innerConjugator)⁻¹)
    firstRepresentative.symm
  exact secondRepresentative.trans
    (projectedInner.trans (outerProduct.trans (productFactors.trans representativeTransport)))

omit [IsSepClosed κ] [IsNormalIntegral X₂] [IsAffine U₂] [IsNormalIntegral U₂]
  [GeometricallyIntegral c₂] [GeometricallyConnected (j₂ ≫ c₂)] in
/-- Every actual scheme isomorphism admits a representative of its canonical
full outer class preserving the original finite-field arithmetic maps. The
representative is transported from the native generic-field map through actual
fiber-functor comparisons, and no coefficient linearity is assumed. -/
theorem exists_marked_representative_of_schemeIso
    {Ω Ω' : Type} [Field Ω] [Field Ω'] [IsSepClosed Ω] [IsSepClosed Ω']
    (x : Spec (.of Ω) ⟶ U₁) (y : Spec (.of Ω') ⟶ U₂) (I : U₁ ≅ U₂) :
    ∃ e : π₁ᵉᵗ(x) ≃ₜ* π₁ᵉᵗ(y),
      FullOuterEquiv.mk e = FullOuterEquiv.ofSchemeIso x y I ∧
      ∀ g : π₁ᵉᵗ(x), arithmeticFundamentalGroupHom k κ (j₂ ≫ c₂) y (e g) =
        arithmeticFundamentalGroupHom k κ (j₁ ≫ c₁) x g := by
  obtain ⟨_v, Φ, hsource, a, ha, _E, _hcomp, _hnative, _hmk, hmark⟩ :=
    exists_schemeIso_native_first_comparison k κ c₁ c₂ j₁ j₂ I
  obtain ⟨sx⟩ := nonempty_fiber_iso x x₁
  obtain ⟨sy⟩ := nonempty_fiber_iso x₂ y
  let T : π₁ᵉᵗ(x₁) ≃ₜ* π₁ᵉᵗ(x₂) :=
    schemeIsoFieldSourceGroupEquiv Φ a ha p₁ p₂ I hsource
  let tI : pullback I.hom ⋙ fiber x₁ ≅ fiber x₂ :=
    schemeIsoFieldSourceFiberIso Φ a ha p₁ p₂ I hsource
  let e : π₁ᵉᵗ(x) ≃ₜ* π₁ᵉᵗ(y) :=
    (continuousConjAut sx).trans (T.trans (continuousConjAut sy))
  let t : pullback I.hom ⋙ fiber x ≅ fiber y :=
    Functor.isoWhiskerLeft (pullback I.hom) sx ≪≫ tI ≪≫ sy
  have ht (g : π₁ᵉᵗ(x)) : autHomOfCompIso (pullback I.hom) t g = e g := by
    change autHomOfCompIso (pullback I.hom)
        (Functor.isoWhiskerLeft (pullback I.hom) sx ≪≫ tI ≪≫ sy) g =
      sy.conjAut (schemeIsoFieldSourceGroupEquiv Φ a ha p₁ p₂ I hsource (sx.conjAut g))
    have nativeCoordinate : T (sx.conjAut g) =
        autHomOfCompIso (pullback I.hom) tI (sx.conjAut g) :=
      schemeIsoFieldSourceGroupEquiv_eq_autHom Φ a ha p₁ p₂ I hsource (sx.conjAut g)
    have transportedCoordinate :=
      congrArg (fun z : π₁ᵉᵗ(x₂) => sy.conjAut z) nativeCoordinate
    refine Eq.trans ?_ transportedCoordinate.symm
    simp only [autHomOfCompIso_apply, Iso.trans_conjAut]
    have hwhisker :
        (Functor.isoWhiskerLeft (pullback I.hom) sx).conjAut
            (((Functor.whiskeringLeft _ _ FintypeCat).obj (pullback I.hom)).mapAut
              (fiber x) g) =
          ((Functor.whiskeringLeft _ _ FintypeCat).obj (pullback I.hom)).mapAut
            (fiber x₁) (sx.conjAut g) := by
      apply Aut.ext
      exact (Functor.map_conjAut
        ((Functor.whiskeringLeft _ _ FintypeCat).obj (pullback I.hom)) sx g).symm
    exact congrArg (fun b => sy.conjAut (tI.conjAut b)) hwhisker
  refine ⟨e, ?_, fun g => ?_⟩
  · apply Eq.symm
    apply (FullOuterEquiv.ofSchemeIso_eq_mk_iff x y I t e).2
    refine ⟨1, fun g => ?_⟩
    simpa only [one_mul, inv_one, mul_one] using ht g
  · change arithmeticFundamentalGroupHom k κ (j₂ ≫ c₂) y
        (continuousConjAut sy (T (continuousConjAut sx g))) = _
    have targetArithmetic := arithmeticFundamentalGroupHom_fiberIso_of_finite_base
      k κ (j₂ ≫ c₂) x₂ y sy (T (continuousConjAut sx g))
    have nativeArithmetic : (π₂) (T (continuousConjAut sx g)) =
        (π₁) (continuousConjAut sx g) := hmark (continuousConjAut sx g)
    have sourceArithmetic := arithmeticFundamentalGroupHom_fiberIso_of_finite_base
      k κ (j₁ ≫ c₁) x x₁ sx g
    exact targetArithmetic.trans (nativeArithmetic.trans sourceArithmetic)

/-- The full outer fundamental-group map is injective for the original smooth
geometrically integral affine curves, with intrinsic hyperbolicity on the target.
No compactification, function-field presentation, arithmetic marking, or
coefficient linearity of the scheme isomorphisms is supplied by the caller. -/
theorem finiteField_smoothAffine_fullOuter_injective
    (k κ : Type) [Field k] [Finite k] [Field κ] [IsAlgClosed κ]
    [Algebra k κ] [IsSepClosure k κ]
    {X Y : Scheme} [IsAffine X] [IsAffine Y]
    (f : X ⟶ Spec (.of k)) (g : Y ⟶ Spec (.of k))
    [SmoothOfRelativeDimension 1 f] [GeometricallyIntegral f]
    [SmoothOfRelativeDimension 1 g] [GeometricallyIntegral g]
    {ΩX ΩY : Type} [Field ΩX] [Field ΩY] [IsSepClosed ΩX] [IsSepClosed ΩY]
    (x : Spec (.of ΩX) ⟶ X) (y : Spec (.of ΩY) ⟶ Y)
    (hhyper : GeometricallyHyperbolicAffine k κ g) :
    let _ : IsIntegral X := GeometricallyIntegral.isIntegral_of_subsingleton f
    let _ : IsIntegral Y := GeometricallyIntegral.isIntegral_of_subsingleton g
    Function.Injective (FullOuterEquiv.ofSchemeIso x y) := by
  intro hX hY
  have : Smooth f := SmoothOfRelativeDimension.smooth 1 f
  have : Smooth g := SmoothOfRelativeDimension.smooth 1 g
  have : IsNormalIntegral X := Smooth.isNormalIntegral_of_isIntegral f
  have : IsNormalIntegral Y := Smooth.isNormalIntegral_of_isIntegral g
  let : Algebra k X.functionField := (baseToFunctionField f).toAlgebra
  let : Algebra k Y.functionField := (baseToFunctionField g).toAlgebra
  obtain ⟨M, j, hj, hjBase, hM⟩ :=
    exists_geometricallyIntegral_curveModel_openImmersion k f
  obtain ⟨N, l, hl, hlBase, hN⟩ :=
    exists_geometricallyIntegral_curveModel_openImmersion k g
  have : IsOpenImmersion j := hj
  have : IsOpenImmersion l := hl
  have : GeometricallyIntegral M.toBase := hM
  have : GeometricallyIntegral N.toBase := hN
  have : Smooth N.toBase := SmoothOfRelativeDimension.smooth 1 N.toBase
  have : IsNormalIntegral N.C := Smooth.isNormalIntegral_of_isIntegral N.toBase
  have : GeometricallyIntegral (l ≫ N.toBase) := hlBase.symm ▸ inferInstance
  have : GeometricallyConnected (l ≫ N.toBase) :=
    GeometricallyIrreducible.geometricallyConnected (l ≫ N.toBase)
  exact fullOuter_ofSchemeIso_injective k κ M.toBase N.toBase j l
    ((geometricallyHyperbolicAffine_iff k κ N.toBase l).mp (hlBase.symm ▸ hhyper)) x y

end AnabelianGeometry.FiniteField

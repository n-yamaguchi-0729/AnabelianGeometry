/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Geometry.Curves.GeometricGenus
public import Nyll.AlgebraicCurves.Geometry.Curves.SmoothProperCurveBase
public import Nyll.AlgebraicCurves.Models.Construction.OfSmoothProperCurve
public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.OuterIsomorphisms.FullOuterSchemeIsomorphism
public import Nyll.AnabelianGeometry.FiniteField.ConstantCovers.ConstantCoverHyperbolicity
public import Nyll.AnabelianGeometry.FiniteField.GenusZeroConstantModel
public import Nyll.EtaleFundamentalGroups.FiniteEtale.Integral
public import Nyll.EtaleFundamentalGroups.GaloisCategories.FiberIso
public import Nyll.EtaleFundamentalGroups.GaloisCategories.Functoriality
public import Nyll.EtaleFundamentalGroups.GaloisCategories.GaloisObjectQuotient
public import Nyll.EtaleFundamentalGroups.GeometricFiber.ArithmeticSurjective
public import Nyll.EtaleFundamentalGroups.GeometricFiber.BasePoint
public import Nyll.EtaleFundamentalGroups.GeometricFiber.FieldIsomorphismSource
public import Nyll.EtaleFundamentalGroups.GeometricFiber.Functoriality
public import Nyll.EtaleFundamentalGroups.GeometricFiber.GenericPointSurjective
public import Nyll.EtaleFundamentalGroups.GeometricFiber.PointedCover
public import Nyll.ProCGroups.Abelian.ArithmeticFirstQuotient
public import Nyll.ProCGroups.Abelian.ArithmeticMixedCongr
public import Nyll.ProCGroups.Abelian.SigmaMixedQuotient
public import Nyll.SchemeTheory.FunctionFields.GeometricIntegrality
public import Nyll.SchemeTheory.FunctionFields.StructureMorphism
public import Nyll.SchemeTheory.LocalGeometry.SmoothGenericNormal
public import StacksFrontier.AlgebraicGeometry.Variety.GeometricIrreducibleComponents.ConnectedComponents
public import Nyll.AnabelianGeometry.GrothendieckConjecture.Full.FiniteField.AffineCurves.FullCoverReconstruction
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.CoverFirstSchemeRigidity
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.CoverFirstDescent
public import Nyll.AnabelianGeometry.GrothendieckConjecture.Full.FiniteField.AffineCurves.FullOuterSchemeRigidity
public import Nyll.EtaleFundamentalGroups.GeometricFiber.ArithmeticFieldExtensionConjugacy
public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.CoverComparison.FiniteGaloisPointConjugacy
public import Nyll.EtaleFundamentalGroups.GaloisCovers.OpenNormalUniverse
public import Nyll.EtaleFundamentalGroups.GaloisCovers.FullGroupCoverCofinality
public import Nyll.AlgebraicCurves.Models.Construction.GenericSourceFieldPresentation
public import Nyll.SchemeTheory.LocalGeometry.IntegralSmooth
public import Nyll.SchemeTheory.LocalGeometry.SmoothStalks

/-!
# Realizing an original marked full fundamental-group isomorphism

Actual cofinal covering reconstructions all descend to one fixed base
isomorphism: their original first maps agree up to inner conjugation and
first-map rigidity identifies the schemes. The resulting finite Galois
pointings give one full inner conjugator by compactness. Arithmetic marking
remains an explicit hypothesis; the conjugator need not be geometric.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.PreGaloisCategory
open AlgebraicGeometry AlgebraicGeometry.FiniteEtale AlgebraicCurve
open AlgebraicGeometry.SmoothProperCurve EtaleFundamentalGroups EtaleFundamentalGroups.Inertia
open ProCGroups ProCGroups.Abelian ProCGroups.Abelian.MixedAbelianProSigma
open AnabelianGeometry.ArithmeticIsomorphisms

namespace AnabelianGeometry.FiniteField

attribute [local instance] threeStepKernelCompact

variable (k κ : Type) [Field k] [Finite k] [Field κ]
  [Algebra k κ] [IsSepClosure k κ] [IsAlgClosed κ]
  {C₁ C₂ : Scheme} [IsIntegral C₁] [IsIntegral C₂]
  (c₁ : C₁ ⟶ Spec (.of k)) (c₂ : C₂ ⟶ Spec (.of k))
  [IsProper c₁] [SmoothOfRelativeDimension 1 c₁] [GeometricallyIntegral c₁]
  [IsProper c₂] [SmoothOfRelativeDimension 1 c₂] [GeometricallyIntegral c₂]
  (U : C₁.Opens) (V : C₂.Opens)
  [IsIntegral U] [IsNormalIntegral U] [IsAffine U]
  [IsIntegral V] [IsNormalIntegral V] [IsAffine V]

local notation "F₁" => (AlgebraicGeometry.Scheme.functionField (U : Scheme))
local notation "F₂" => (AlgebraicGeometry.Scheme.functionField (V : Scheme))
local notation "Ω₁" => SeparableClosure F₁
local notation "Ω₂" => SeparableClosure F₂
local notation "p₁" =>
  (AlgebraicGeometry.Scheme.fromSpecStalk (U : Scheme)) (genericPoint (U : Scheme))
local notation "p₂" =>
  (AlgebraicGeometry.Scheme.fromSpecStalk (V : Scheme)) (genericPoint (V : Scheme))
local notation "s" => (AlgebraicGeometry.Scheme.genericExtensionMorphism (U : Scheme)) Ω₁
local notation "t" => (AlgebraicGeometry.Scheme.genericExtensionMorphism (V : Scheme)) Ω₂
local notation "π₁" => arithmeticFundamentalGroupHom k κ (U.ι ≫ c₁) s
local notation "π₂" => arithmeticFundamentalGroupHom k κ (V.ι ≫ c₂) t

/-- A marked full isomorphism of the native fundamental groups of affine
hyperbolic curves is induced by one actual scheme isomorphism, up to a full
inner automorphism. The same scheme realizes every actual finite Galois
cover; no finite-level reconstruction or compatibility premise is assumed. -/
theorem finiteField_marked_full_native_realization
    (e : π₁ᵉᵗ(s) ≃ₜ* π₁ᵉᵗ(t)) (he : ∀ z, π₂ (e z) = π₁ z)
    (hhyper : 0 < 2 * (SmoothProperCurve.geometricGenus k c₁ : ℤ) - 2 +
      (Nat.card (GeometricBoundaryPoint k κ c₁ U.ι) : ℤ)) :
    ∃ I : (U : Scheme) ≅ V, ∀ tI : pullback I.hom ⋙ fiber s ≅ fiber t,
      ∃ δ : π₁ᵉᵗ(t), ∀ g : π₁ᵉᵗ(s),
        autHomOfCompIso (pullback I.hom) tI g = δ * e g * δ⁻¹ := by
  classical
  have : Smooth c₁ := SmoothOfRelativeDimension.smooth 1 c₁
  have : Smooth c₂ := SmoothOfRelativeDimension.smooth 1 c₂
  have : IsNormalIntegral C₁ := Smooth.isNormalIntegral_of_isIntegral c₁
  have : IsNormalIntegral C₂ := Smooth.isNormalIntegral_of_isIntegral c₂
  have : IsLocallyNoetherian C₁ := LocallyOfFiniteType.isLocallyNoetherian c₁
  have : IsLocallyNoetherian C₂ := LocallyOfFiniteType.isLocallyNoetherian c₂
  have : GeometricallyIntegral (U.ι ≫ c₁) := GeometricallyIntegral.comp_of_isOpenImmersion U.ι c₁
  have : GeometricallyIntegral (V.ι ≫ c₂) := GeometricallyIntegral.comp_of_isOpenImmersion V.ι c₂
  have : GeometricallyConnected (U.ι ≫ c₁) := GeometricallyIrreducible.geometricallyConnected _
  have : GeometricallyConnected (V.ι ≫ c₂) := GeometricallyIrreducible.geometricallyConnected _
  let : Algebra k F₁ := (baseToFunctionField (U.ι ≫ c₁)).toAlgebra
  let : Algebra k F₂ := (baseToFunctionField (V.ι ≫ c₂)).toAlgebra
  have : IsDominant p₁ := AlgebraicGeometry.isDominant_fromSpecStalk_genericPoint (U : Scheme)
  have : IsDominant p₂ := AlgebraicGeometry.isDominant_fromSpecStalk_genericPoint (V : Scheme)
  have : SmoothOfRelativeDimension 1 (U.ι ≫ c₁) := smoothOfRelativeDimension_comp 0 1 U.ι c₁
  have : SmoothOfRelativeDimension 1 (V.ι ≫ c₂) := smoothOfRelativeDimension_comp 0 1 V.ι c₂
  have : Smooth (V.ι ≫ c₂) := SmoothOfRelativeDimension.smooth 1 (V.ι ≫ c₂)
  let data := CurveModel.genericFieldSourceRatFuncAlgebra (U.ι ≫ c₁) p₁
    (fromSpecStalk_genericPoint_comp_base (U.ι ≫ c₁))
  let : Algebra (RatFunc k) F₁ := data.val
  have : IsScalarTower k (RatFunc k) F₁ := data.property.1
  have : FunctionField k F₁ := data.property.2.1
  have hker : (π₁).toMonoidHom.ker.map e.toMonoidHom = (π₂).toMonoidHom.ker := by
    apply Subgroup.ext
    intro z
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact (he w).trans hw
    · intro hz
      refine ⟨e.symm z, ?_, e.apply_symm_apply z⟩
      change π₁ (e.symm z) = 1
      rw [← he, e.apply_symm_apply]
      exact hz
  let q := arithmeticCongr Set.univ (π₁).toMonoidHom.ker (π₂).toMonoidHom.ker e hker
  have hq (z) : arithmeticProjection Set.univ π₂ (q z) = arithmeticProjection Set.univ π₁ z :=
    arithmeticCongr_over_base Set.univ π₁ π₂ e hker he z
  have hhyperV := (hyperbolic_iff_of_marked_mixed k κ c₁ c₂ U.ι V.ι s t Set.univ q hq).mp hhyper
  let : Algebra k C₂.functionField := (baseToFunctionField c₂).toAlgebra
  let M := CurveModel.ofSmoothProperCurve c₂
  let targetOpen : (V : Scheme) ⟶ M.C := V.ι
  have : IsLocallyNoetherian (V : Scheme) := isLocallyNoetherian_of_isOpenImmersion V.ι
  have : IsOpenImmersion targetOpen := inferInstanceAs (IsOpenImmersion V.ι)
  have : QuasiCompact targetOpen := inferInstanceAs (QuasiCompact V.ι)
  have : QuasiSeparated targetOpen := inferInstanceAs (QuasiSeparated V.ι)
  obtain ⟨A₀, hA₀, a₀, _⟩ := exists_galois_object_point_stabilizer_eq_any_universe (fiber s) ⊤
  let : IsGalois A₀ := hA₀
  obtain ⟨D₀, hD₀, _z₀, _d₀, _hd₀, hrec₀⟩ :=
    exists_cofinal_full_cover_reconstruction k κ C₂.functionField c₁ U M
      targetOpen s t e he hhyper A₀ a₀
  let : IsGalois D₀ := hD₀
  let : IsIntegral D₀.left := isIntegral_left_of_isConnected_finiteEtale D₀
  let xD₀ := D₀.left.genericExtensionMorphism (SeparableClosure D₀.left.functionField)
  obtain ⟨B₀, hB₀, hrec₀⟩ := hrec₀
  let : IsGalois B₀ := hB₀
  let : IsIntegral B₀.left := isIntegral_left_of_isConnected_finiteEtale B₀
  let xB₀ := B₀.left.genericExtensionMorphism (SeparableClosure B₀.left.functionField)
  obtain ⟨sD₀, sB₀, r₀, f₀, tf₀, hr₀, I₀, hI₀, dC₀, hfirst₀, _hpoint₀⟩ := hrec₀
  obtain ⟨v₀, Φ₀, hsource₀, aΩ₀, haΩ₀, E₀, hcomp₀, hnative₀, hmk₀, hmark₀⟩ :=
    exists_schemeIso_native_first_comparison k κ c₁ c₂ U.ι V.ι I₀
  let tI₀ := schemeIsoFieldSourceFiberIso Φ₀ aΩ₀ haΩ₀ p₁ p₂ I₀ hsource₀
  have hT₀ (g : π₁ᵉᵗ(s)) : π₂ (autHomOfCompIso (pullback I₀.hom) tI₀ g) = π₁ g := by
    have presentation := schemeIsoFieldSourceGroupEquiv_eq_autHom Φ₀ aΩ₀ haΩ₀ p₁ p₂ I₀ hsource₀ g
    exact (congrArg π₂ presentation).symm.trans (hmark₀ g)
  let base := specMap k κ
  let Y := Limits.pullback base (V.ι ≫ c₂)
  have hConn : ConnectedSpace Y := GeometricallyConnected.geometrically_connectedSpace base
    (Limits.pullback.snd base (V.ι ≫ c₂)) (Limits.pullback.fst base (V.ι ≫ c₂))
    (IsPullback.of_hasPullback base (V.ι ≫ c₂)).flip
  have : Nonempty Y := hConn.toNonempty
  have : IsIntegral Y := isIntegral_of_smooth_of_preconnectedSpace
    (Limits.pullback.fst base (V.ι ≫ c₂))
  have : IsAffine Y := isAffine_of_isAffineHom (Limits.pullback.snd base (V.ι ≫ c₂))
  have : IsIntegrallyClosed Γ(Spec (.of κ), ⊤) := IsIntegrallyClosed.of_equiv
    (Scheme.ΓSpecIso (.of κ)).symm.commRingCatIsoToRingEquiv
  have : IsNormalIntegral Y := IsNormalIntegral.of_stalks Y
    (fun z => (Smooth.isDomain_and_isIntegrallyClosed_stalk
      (Limits.pullback.fst base (V.ι ≫ c₂)) z).2)
  have : Fact (ringChar k).Prime := ⟨CharP.char_is_prime k (ringChar k)⟩
  have : CharP κ (ringChar k) :=
    charP_of_injective_algebraMap (algebraMap k κ).injective (ringChar k)
  let : Algebra k Ω₂ := ((algebraMap F₂ Ω₂).comp (algebraMap k F₂)).toAlgebra
  have : IsScalarTower k F₂ Ω₂ := IsScalarTower.of_algebraMap_eq' rfl
  let α : κ →ₐ[k] Ω₂ := IsSepClosed.lift (K := k) (L := κ) (M := Ω₂)
  let : Algebra κ Ω₂ := α.toRingHom.toAlgebra
  have : IsScalarTower k κ Ω₂ := IsScalarTower.of_algebraMap_eq fun z => (α.commutes z).symm
  obtain ⟨d₀, hd₀⟩ := exists_descended_first_realization_of_cover c₂ V.ι (ringChar k) F₂ Ω₂ p₂
    (fromSpecStalk_genericPoint_comp_base (V.ι ≫ c₂)) (U.ι ≫ c₁) s
    D₀ B₀ xD₀ xB₀ sD₀ sB₀ f₀ I₀ hI₀ tf₀ tI₀ (ContinuousMonoidHom.ofClass e) he hT₀
    (ContinuousMonoidHom.ofClass r₀) hr₀ dC₀ hfirst₀
  let conjugator₀ : ArithmeticFirstQuotient (π₂).toMonoidHom.ker := d₀
  have hfixed (g : π₁ᵉᵗ(s)) : E₀ (arithmeticFirstMk (π₁).toMonoidHom.ker g) =
      conjugator₀ * arithmeticFirstMk (π₂).toMonoidHom.ker (e g) * conjugator₀⁻¹ := by
    have presentation := schemeIsoFieldSourceGroupEquiv_eq_autHom Φ₀ aΩ₀ haΩ₀ p₁ p₂ I₀ hsource₀ g
    exact (hmk₀ g).trans ((congrArg (arithmeticFirstMk (π₂).toMonoidHom.ker) presentation).trans
      (hd₀ g))
  refine ⟨I₀, fun tI => ?_⟩
  apply exists_conjugator_of_galoisCover_pointings t e (autHomOfCompIso (pullback I₀.hom) tI)
  intro W hW w
  let : IsGalois W := hW
  obtain ⟨A, hA, a, ha⟩ := exists_pointed_galois_source_of_fullEquiv s t e W w
  let : IsGalois A := hA
  obtain ⟨D, hD, z, d, hz, hrec⟩ :=
    exists_cofinal_full_cover_reconstruction k κ C₂.functionField c₁ U M
      targetOpen s t e he hhyper A a
  let : IsGalois D := hD
  let : IsIntegral D.left := isIntegral_left_of_isConnected_finiteEtale D
  let xD := D.left.genericExtensionMorphism (SeparableClosure D.left.functionField)
  obtain ⟨B, hB, hrec⟩ := hrec
  let : IsGalois B := hB
  let : IsIntegral B.left := isIntegral_left_of_isConnected_finiteEtale B
  let xB := B.left.genericExtensionMorphism (SeparableClosure B.left.functionField)
  obtain ⟨sD, sB, r, f, tf, hr, I, hI, dC, hfirst, hpoint⟩ := hrec
  have hfixedI : I₀ = I := schemeIso_eq_fixed_of_cover_first_realization
    (k := k) (κ := κ) (c₁ := c₁) (c₂ := c₂) (j₁ := U.ι) (j₂ := V.ι)
    (u₁ := I₀) (u₂ := I) (v₁ := v₀) (hu₁ := hcomp₀)
    (Φ := Φ₀) (hsource₁ := hsource₀) (a := aΩ₀) (ha := haΩ₀)
    (e₁ := E₀) (he₁ := hnative₀) (hhyperbolic := hhyperV)
    (ContinuousMonoidHom.ofClass e) he conjugator₀ hfixed
    D B xD xB sD sB f hI tf (ContinuousMonoidHom.ofClass r) hr dC hfirst
  obtain ⟨h, hh⟩ := exists_pointed_target_map_of_full_cover_square
    s t e A a W w ha D d z hz B xD xB sD sB r hr
  subst I
  obtain ⟨y, hy⟩ := hpoint tI
  refine ⟨(fiber t).map h y, ?_⟩
  have hm := galoisObjectIntertwiningPoint_map (fiber t) π₁ᵉᵗ(t)
    e (autHomOfCompIso (pullback I₀.hom) tI) B W h
    (sB.hom.app B (liftedFiberPoint B xB)) y hy
  rw [hh] at hm
  exact hm

/-- An original arithmetic-marked full fundamental-group isomorphism at any
geometric points determines exactly one scheme isomorphism modulo full inner
conjugation. The marking remains an explicit hypothesis on the given map. -/
theorem finiteField_marked_full_realization
    {Ω Ω' : Type} [Field Ω] [Field Ω'] [IsSepClosed Ω] [IsSepClosed Ω']
    (x : Spec (.of Ω) ⟶ (U : Scheme)) (y : Spec (.of Ω') ⟶ (V : Scheme))
    (e : π₁ᵉᵗ(x) ≃ₜ* π₁ᵉᵗ(y))
    (he : ∀ g, arithmeticFundamentalGroupHom k κ (V.ι ≫ c₂) y (e g) =
      arithmeticFundamentalGroupHom k κ (U.ι ≫ c₁) x g)
    (hhyper : 0 < 2 * (SmoothProperCurve.geometricGenus k c₁ : ℤ) - 2 +
      (Nat.card (GeometricBoundaryPoint k κ c₁ U.ι) : ℤ)) :
    ∃! I : (U : Scheme) ≅ V, FullOuterEquiv.ofSchemeIso x y I = FullOuterEquiv.mk e := by
  obtain ⟨sx⟩ := nonempty_fiber_iso s x
  obtain ⟨sy⟩ := nonempty_fiber_iso y t
  let a : π₁ᵉᵗ(s) ≃ₜ* π₁ᵉᵗ(x) := continuousConjAut sx
  let b : π₁ᵉᵗ(y) ≃ₜ* π₁ᵉᵗ(t) := continuousConjAut sy
  let en : π₁ᵉᵗ(s) ≃ₜ* π₁ᵉᵗ(t) := a.trans (e.trans b)
  have hen (g : π₁ᵉᵗ(s)) : π₂ (en g) = π₁ g := by
    change arithmeticFundamentalGroupHom k κ (V.ι ≫ c₂) t
        (continuousConjAut sy (e (continuousConjAut sx g))) = _
    rw [arithmeticFundamentalGroupHom_fiberIso_of_finite_base k κ (V.ι ≫ c₂) y t sy, he]
    exact arithmeticFundamentalGroupHom_fiberIso_of_finite_base k κ (U.ι ≫ c₁) s x sx g
  obtain ⟨I, hI⟩ := finiteField_marked_full_native_realization k κ c₁ c₂ U V en hen hhyper
  let ti : pullback I.hom ⋙ fiber x ≅ fiber y :=
    pullbackFiberIso I.hom x ≪≫ (nonempty_fiber_iso (x ≫ I.hom) y).some
  let tn : pullback I.hom ⋙ fiber s ≅ fiber t :=
    Functor.isoWhiskerLeft (pullback I.hom) sx ≪≫ ti ≪≫ sy
  obtain ⟨δ, hδ⟩ := hI tn
  have ht (g : π₁ᵉᵗ(s)) : autHomOfCompIso (pullback I.hom) tn g =
      b (autHomOfCompIso (pullback I.hom) ti (a g)) := by
    change autHomOfCompIso (pullback I.hom)
        (Functor.isoWhiskerLeft (pullback I.hom) sx ≪≫ ti ≪≫ sy) g =
      sy.conjAut (autHomOfCompIso (pullback I.hom) ti (sx.conjAut g))
    simp only [autHomOfCompIso_apply, Iso.trans_conjAut]
    have hwhisker :
        (Functor.isoWhiskerLeft (pullback I.hom) sx).conjAut
            (((Functor.whiskeringLeft _ _ FintypeCat).obj (pullback I.hom)).mapAut
              (fiber s) g) =
          ((Functor.whiskeringLeft _ _ FintypeCat).obj (pullback I.hom)).mapAut
            (fiber x) (sx.conjAut g) := by
      apply Aut.ext
      exact (Functor.map_conjAut
        ((Functor.whiskeringLeft _ _ FintypeCat).obj (pullback I.hom)) sx g).symm
    exact congrArg (fun q => sy.conjAut (ti.conjAut q)) hwhisker
  have hclass : FullOuterEquiv.ofSchemeIso x y I = FullOuterEquiv.mk e := by
    apply (FullOuterEquiv.ofSchemeIso_eq_mk_iff x y I ti e).2
    refine ⟨b.symm δ, fun g => ?_⟩
    have hh : b (autHomOfCompIso (pullback I.hom) ti g) = δ * b (e g) * δ⁻¹ := by
      simpa only [en, ContinuousMulEquiv.trans_apply, a.apply_symm_apply] using
        (ht (a.symm g)).symm.trans (hδ (a.symm g))
    have hm := congrArg b.symm hh
    simpa only [map_mul, map_inv, b.symm_apply_apply] using hm
  refine ⟨I, hclass, fun J hJ => ?_⟩
  have : Smooth c₁ := SmoothOfRelativeDimension.smooth 1 c₁
  have : IsNormalIntegral C₁ := Smooth.isNormalIntegral_of_isIntegral c₁
  have : GeometricallyIntegral (U.ι ≫ c₁) :=
    GeometricallyIntegral.comp_of_isOpenImmersion U.ι c₁
  have : GeometricallyConnected (U.ι ≫ c₁) :=
    GeometricallyIrreducible.geometricallyConnected (U.ι ≫ c₁)
  have hinv : FullOuterEquiv.ofSchemeIso y x J.symm = FullOuterEquiv.ofSchemeIso y x I.symm := by
    rw [FullOuterEquiv.ofSchemeIso_symm, FullOuterEquiv.ofSchemeIso_symm, hJ, hclass]
  have hsame := fullOuter_ofSchemeIso_injective k κ c₂ c₁ V.ι U.ι hhyper y x hinv
  apply Iso.ext
  exact congrArg Iso.inv hsame

/-- The actual canonical full outer class of a scheme isomorphism, together
with the proved existence of a representative preserving the original arithmetic maps. -/
def finiteField_marked_full_isomMap
    {Ω Ω' : Type} [Field Ω] [Field Ω'] [IsSepClosed Ω] [IsSepClosed Ω']
    (x : Spec (.of Ω) ⟶ (U : Scheme)) (y : Spec (.of Ω') ⟶ (V : Scheme))
    (I : (U : Scheme) ≅ V) :
    MarkedFullOuterEquiv
      (arithmeticFundamentalGroupHom k κ (U.ι ≫ c₁) x).toMonoidHom
      (arithmeticFundamentalGroupHom k κ (V.ι ≫ c₂) y).toMonoidHom :=
  ⟨FullOuterEquiv.ofSchemeIso x y I, by
    have : Smooth c₂ := SmoothOfRelativeDimension.smooth 1 c₂
    have : IsNormalIntegral C₂ := Smooth.isNormalIntegral_of_isIntegral c₂
    have : GeometricallyIntegral (V.ι ≫ c₂) :=
      GeometricallyIntegral.comp_of_isOpenImmersion V.ι c₂
    have : GeometricallyConnected (V.ι ≫ c₂) :=
      GeometricallyIrreducible.geometricallyConnected (V.ι ≫ c₂)
    obtain ⟨e, hclass, hmark⟩ :=
      exists_marked_representative_of_schemeIso k κ c₁ c₂ U.ι V.ι x y I
    exact ⟨⟨e, hmark⟩, hclass⟩⟩

/-- The canonical scheme map is bijective onto precisely those full inner
classes admitting an arithmetic-marked representative. -/
theorem finiteField_marked_full_isomMap_bijective
    {Ω Ω' : Type} [Field Ω] [Field Ω'] [IsSepClosed Ω] [IsSepClosed Ω']
    (x : Spec (.of Ω) ⟶ (U : Scheme)) (y : Spec (.of Ω') ⟶ (V : Scheme))
    (hhyper : 0 < 2 * (SmoothProperCurve.geometricGenus k c₁ : ℤ) - 2 +
      (Nat.card (GeometricBoundaryPoint k κ c₁ U.ι) : ℤ)) :
    Function.Bijective (finiteField_marked_full_isomMap k κ c₁ c₂ U V x y) := by
  constructor
  · intro I J h
    obtain ⟨e, he⟩ := (finiteField_marked_full_isomMap k κ c₁ c₂ U V x y I).property
    obtain ⟨K, _hK, hunique⟩ :=
      finiteField_marked_full_realization k κ c₁ c₂ U V x y e.val e.property hhyper
    have hI : FullOuterEquiv.ofSchemeIso x y I = FullOuterEquiv.mk e.val := he.symm
    have hJ : FullOuterEquiv.ofSchemeIso x y J = FullOuterEquiv.mk e.val :=
      (congrArg Subtype.val h).symm.trans he.symm
    exact (hunique I hI).trans (hunique J hJ).symm
  · rintro ⟨q, e, he⟩
    obtain ⟨I, hI, _hunique⟩ :=
      finiteField_marked_full_realization k κ c₁ c₂ U V x y e.val e.property hhyper
    refine ⟨I, Subtype.ext ?_⟩
    exact hI.trans he

/-- The full Isom correspondence for affine hyperbolic curves over a finite
field. The target consists of full inner classes with a representative preserving
the original arithmetic maps; the scheme isomorphisms need not be base-linear. -/
def finiteField_marked_full_isomEquiv
    {Ω Ω' : Type} [Field Ω] [Field Ω'] [IsSepClosed Ω] [IsSepClosed Ω']
    (x : Spec (.of Ω) ⟶ (U : Scheme)) (y : Spec (.of Ω') ⟶ (V : Scheme))
    (hhyper : 0 < 2 * (SmoothProperCurve.geometricGenus k c₁ : ℤ) - 2 +
      (Nat.card (GeometricBoundaryPoint k κ c₁ U.ι) : ℤ)) :
    ((U : Scheme) ≅ V) ≃
      MarkedFullOuterEquiv
        (arithmeticFundamentalGroupHom k κ (U.ι ≫ c₁) x).toMonoidHom
        (arithmeticFundamentalGroupHom k κ (V.ι ≫ c₂) y).toMonoidHom :=
  Equiv.ofBijective (finiteField_marked_full_isomMap k κ c₁ c₂ U V x y)
    (finiteField_marked_full_isomMap_bijective k κ c₁ c₂ U V x y hhyper)

/-- The Isom correspondence retains the original canonical scheme-induced class. -/
@[simp]
theorem finiteField_marked_full_isomEquiv_apply_class
    {Ω Ω' : Type} [Field Ω] [Field Ω'] [IsSepClosed Ω] [IsSepClosed Ω']
    (x : Spec (.of Ω) ⟶ (U : Scheme)) (y : Spec (.of Ω') ⟶ (V : Scheme))
    (hhyper : 0 < 2 * (SmoothProperCurve.geometricGenus k c₁ : ℤ) - 2 +
      (Nat.card (GeometricBoundaryPoint k κ c₁ U.ι) : ℤ)) (I : (U : Scheme) ≅ V) :
    (finiteField_marked_full_isomEquiv k κ c₁ c₂ U V x y hhyper I).val =
      FullOuterEquiv.ofSchemeIso x y I :=
  rfl

/-- The weak full-group conclusion: an actual arithmetic-marked continuous
fundamental-group isomorphism yields an actual scheme isomorphism. -/
theorem finiteField_marked_full_weak
    {Ω Ω' : Type} [Field Ω] [Field Ω'] [IsSepClosed Ω] [IsSepClosed Ω']
    (x : Spec (.of Ω) ⟶ (U : Scheme)) (y : Spec (.of Ω') ⟶ (V : Scheme))
    (e : π₁ᵉᵗ(x) ≃ₜ* π₁ᵉᵗ(y))
    (he : ∀ g, arithmeticFundamentalGroupHom k κ (V.ι ≫ c₂) y (e g) =
      arithmeticFundamentalGroupHom k κ (U.ι ≫ c₁) x g)
    (hhyper : 0 < 2 * (SmoothProperCurve.geometricGenus k c₁ : ℤ) - 2 +
      (Nat.card (GeometricBoundaryPoint k κ c₁ U.ι) : ℤ)) :
    Nonempty ((U : Scheme) ≅ V) := by
  obtain ⟨I, _hI, _hunique⟩ :=
    finiteField_marked_full_realization k κ c₁ c₂ U V x y e he hhyper
  exact ⟨I⟩

end AnabelianGeometry.FiniteField

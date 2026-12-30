/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.OverQuotient.CoefficientProjection
public import Nyll.AnabelianGeometry.GeometricFundamentalGroup.ProperCurves.MarkedRelativeJacobian
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.CharacteristicPrimaryInertiaDescent
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.DescendedOpenJacobianPrimaryInertiaCoordinate
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.DescendedOpenPrimarySpecializationAction
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.DescendedOpenSplitBoundaryInertia
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.InertiaActionReindex
public import Nyll.JacobianVarieties.Picard.GeometricallyConnected
public import Nyll.ValuedFieldTheory.Valuation.Henselian.InertiaConjugationFromLocalRing

/-! # Characteristic-primary specialization of the actual descended open -/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.FiniteEtale AlgebraicCurve CategoryTheory Limits
open AlgebraicGeometry.RelPicard EtaleFundamentalGroups EtaleFundamentalGroups.Tame
open ProCGroups.Abelian ProCGroups.Abelian.MixedAbelianProSigma
open GoodReductionJacobian GoodReductionJacobian.RelativeGroupLaw
open GoodReductionJacobian.RelativeGroupLaw.UnitMultiplication
open AnabelianGeometry.ArithmeticIsomorphisms AnabelianGeometry.GeometricFundamentalGroup

open AlgebraicGeometry AlgebraicGeometry.FiniteEtale CategoryTheory Limits
open CategoryTheory.PreGaloisCategory CategoryTheory.MonoidalCategory
open AlgebraicGeometry.RelPicard EtaleFundamentalGroups.Tame
open GoodReductionJacobian NeronModelInfra
open GoodReductionJacobian.RelativeGroupLaw
open GoodReductionJacobian.RelativeGroupLaw.UnitMultiplication
open ProCGroups ProCGroups.Abelian JacobianVarieties.Kummer

namespace AnabelianGeometry.WeightFiltration

variable {R E K Ω : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [CharZero R]
  [HenselianLocalRing R] [IsNoetherianRing R] [IsAdicComplete (IsLocalRing.maximalIdeal R) R]
  [IsAlgClosed (IsLocalRing.ResidueField R)]
  [Field E] [Field K] [CharZero E] [CharZero K] [IsAlgClosed K]
  [Algebra R E] [IsFractionRing R E] [Algebra E K] [Algebra R K] [IsScalarTower R E K]
  [IsSepClosure E K] [Field Ω] [IsSepClosed Ω]
  [Algebra E Ω] [Algebra K Ω] [IsScalarTower E K Ω]
  {C U : Scheme} (c : C ⟶ Spec (.of R)) [IsProper c] [SmoothOfRelativeDimension 1 c]
  [GeometricallyConnected c]
  (i : U ⟶ Limits.pullback c (Spec.algebraMap R E)) [IsOpenImmersion i]
  [CompactSpace U] [QuasiSeparatedSpace U]
  [IsIntegral (Limits.pullback c (Spec.algebraMap R K))]
  [IsNormalIntegral (Limits.pullback c (Spec.algebraMap R K))]

local notation "bRE" => Spec.algebraMap R E
local notation "bRK" => Spec.algebraMap R K
local notation "bEK" => Spec.algebraMap E K
local notation "cE" => pullback.snd c bRE
local notation "cK" => pullback.snd c bRK
local notation "sE" => i ≫ cE
local notation "Ubar" => Limits.pullback bEK sE

variable [IsIntegral (Limits.pullback (Spec.algebraMap E K)
  (i ≫ Limits.pullback.snd c (Spec.algebraMap R E)))]
variable [CompactSpace (Limits.pullback (Spec.algebraMap E K)
  (i ≫ Limits.pullback.snd c (Spec.algebraMap R E)) : Scheme)]
variable [Algebra (Limits.pullback (Spec.algebraMap E K)
  (i ≫ Limits.pullback.snd c (Spec.algebraMap R E))).functionField Ω]
variable [IsSepClosure (Limits.pullback (Spec.algebraMap E K)
  (i ≫ Limits.pullback.snd c (Spec.algebraMap R E))).functionField Ω]
variable (V : ValuationSubring K) [Algebra R V] [IsScalarTower R V K]
  [IsLocalHom (algebraMap R V)]
  [Algebra R (IsLocalRing.ResidueField V)] [IsScalarTower R V (IsLocalRing.ResidueField V)]
  [Algebra (IsLocalRing.ResidueField R) (IsLocalRing.ResidueField V)]
  [IsScalarTower R (IsLocalRing.ResidueField R) (IsLocalRing.ResidueField V)]
variable (p : ℕ) [Fact p.Prime] [CharP (IsLocalRing.ResidueField R) p]
variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [CharP k p]
  (s : Spec (.of k) ⟶ Spec (.of R)) (ι : IsLocalRing.ResidueField R →+* k)
  (hs : s = Spec.map (CommRingCat.ofHom ι) ≫ Spec.map (CommRingCat.ofHom (IsLocalRing.residue R)))
  {Us : Scheme} [IsIntegral Us] [IsNormalIntegral Us] [IsLocallyNoetherian Us]
  (M : CurveModel k F) [IsNormalIntegral M.C] (es : M.C ≅ Limits.pullback c s)
  (js : Us ⟶ M.C) [IsOpenImmersion js] [QuasiCompact js] [QuasiSeparated js]
  (ys : Spec (.of (SeparableClosure Us.functionField)) ⟶ Limits.pullback c s)
  (hys : (characteristicPrimaryGenericPoint Us ≫ js) ≫ es.hom = ys)

attribute [local instance] AlgebraicGeometry.SmoothOfRelativeDimension.pullback_snd
  CurveModel.isIntegral CurveModel.isProper CurveModel.smooth

/-- For the original split marked open over a complete strictly Henselian DVR,
its actual characteristic-primary specialization identifies the torsion-free
coinvariants of the valuation inertia action. -/
theorem characteristicPrimarySpecializationLinear_descendedOpen_bijective
    (B : C.IdealSheafData) [IsFiniteEtale (B.subschemeι ≫ c)] [Nonempty B.subscheme]
    (h : bRK = bEK ≫ bRE) {I : Type} (m : I → (Spec (.of E) ⟶ Limits.pullback c bRE))
    (hm : ∀ k, m k ≫ cE = 𝟙 _)
    (hdisj : ∀ k l, k ≠ l → Disjoint (Set.range (m k)) (Set.range (m l)))
    (hmarks : (Set.range i)ᶜ = ⋃ k, Set.range (m k))
    (hp : (p : R) ∈ IsLocalRing.maximalIdeal R) :
    let x := (Ubar).genericExtensionMorphism Ω
    let jη := descendedOpenEtaInclusion c bRE bRK h i
    let yη := x ≫ jη
    let _ : IsOpenImmersion jη := descendedOpen_isOpenImmersion c bRE bRK h i
    ∀ (_hcoef : x ≫ pullback.fst bEK sE = ξ K Ω)
      (_hbase : (x ≫ pullback.snd bEK sE) ≫ sE = ξ E Ω),
    ∀ t : fiber (yη ≫ Limits.pullback.fst c bRK) ≅ fiber (ys ≫ Limits.pullback.fst c s),
    let e := tameProjectionEquivOfCharZero cK jη x
    let l := (V.decompositionSubgroup E).subtype.comp (V.inertiaSubgroup E).subtype
    let ρ := (geometricPrimaryGaloisRepresentation E K sE x p (TwoPrimeSet.primaryCongr p e)).comp l
    let S := characteristicPrimarySpecializationLinear c p jη x yη rfl s ι hs M es js ys hys t
    let _ := tame_abelianProP_padic_isTorsionFree p M js
    ∃ hInv : ∀ d, S.comp (ρ d) = S,
      Function.Bijective (inertiaTorsionFreeDescent p ρ S hInv) := by
  intro x jη yη hj hcoef hbase t e l ρ S hTorsionFree
  let : IsOpenImmersion jη := hj
  let specialGroup := π₁ᵗ(M.toBase, js, characteristicPrimaryGenericPoint Us)
  let : Module.IsTorsionFree ℤ_[p] (Additive (AbelianProPQuotient p specialGroup)) := hTorsionFree
  obtain ⟨mark, D, hD, _, aj, _, hBundle, _, _, haj₀, hcls⟩ :=
    exists_relativePic0_of_finiteEtale_marked_smoothProper R c B
  let : Smooth D.toBase := hBundle.smooth
  let : IsProper D.toBase := hBundle.proper
  let : GeometricallyConnected D.toBase :=
    AlgebraicGeometry.RelPicard.geometricallyConnected_of_representsRelSubPic_algEquivZeroCut
      R c mark D hD
  let hDG : RepresentsRelSubPic c mark (algEquivZeroGroupCut c mark).toSubPicCondition D := hD
  let G : RelativeGroupLaw R D.toBase := hDG.relativeGroupLaw
  let hc : G.IsCommutative := hDG.relativeGroupLaw_isCommutative
  have haj : mark.val ≫ aj.val = (G.one (𝟙 (Spec (.of R)))).val :=
    haj₀.trans hDG.relativeGroupLaw_one.symm
  let gMark := markedProperFiberPoint c mark bRK
  let path : fiber yη ≅ fiber gMark := (nonempty_fiber_iso yη gMark).some
  let T := π₁ᵗ(cK, jη, x)
  let δ : Gal(K/E) := coefficientProjectionConjugator E K Ω sE (x ≫ pullback.snd bEK sE) hbase
  have hConj := ValuationSubring.exists_inertiaAut_conjugate_of_local_valuationRing
    (R := R) (E := E) (K := K) V δ
  obtain ⟨f, hf⟩ := hConj
  let ρ' := ρ.comp f.toMonoidHom
  have hBoundary := descendedOpen_splitBoundary_tameKernel c i V p h m hm hdisj hmarks
    hcoef hbase f.toMonoidHom hf
  have hCoordinate := exists_descendedOpen_jacobianPrimaryInertiaCoordinate
    (R := R) (E := E) (K := K) (Ω := Ω)
    c i x V p mark D hD aj h hcls haj hcoef hbase f.toMonoidHom hf path
  obtain ⟨A, hAsurj, hAvalues, hAker, hArep⟩ := hCoordinate
  let l' := l.comp f.toMonoidHom
  have hSact := characteristicPrimarySpecializationLinear_descendedOpen_invariant
    (E := E) (K := K) (Ω := Ω) R c bRE bRK h i x p s ι hs M es js ys hys t
  have hSrep (d : V.inertiaSubgroup E) (γ : T) :
      S (ρ' d (Additive.ofMul (AbelianProPQuotient.mk p T γ))) =
        S (Additive.ofMul (AbelianProPQuotient.mk p T γ)) := by
    have hi := hSact (l' d)
    have hd : S.comp (ρ' d) = S := hi
    exact LinearMap.congr_fun hd (Additive.ofMul (AbelianProPQuotient.mk p T γ))
  have hSpec := characteristicPrimarySpecializationLinear_inertiaDescent_bijective
    (R := R) (E := E) (K := K) (L := Ω) c G hc V mark aj haj p jη x yη rfl
      s ι hs M es js ys hys t path hBundle hp ρ'
      A hAsurj hSrep hArep (hAker.trans hBoundary) hAvalues
  obtain ⟨hInv, hBij⟩ := hSpec
  exact inertiaTorsionFreeDescent_bijective_of_surjective_reindex p ρ f.toMonoidHom
    f.surjective S hInv hBij

end AnabelianGeometry.WeightFiltration

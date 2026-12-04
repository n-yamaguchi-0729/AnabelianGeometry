/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.GeometricFundamentalGroup.ProperCurves.AuxiliaryJacobianMark
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.DescendedCompleteDVRCharacteristicPrimary

/-! # Characteristic-primary specialization including empty boundary -/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.FiniteEtale AlgebraicCurve CategoryTheory Limits
open EtaleFundamentalGroups EtaleFundamentalGroups.Tame
open ProCGroups.Abelian ProCGroups.Abelian.MixedAbelianProSigma
open AnabelianGeometry.ArithmeticIsomorphisms AnabelianGeometry.GeometricFundamentalGroup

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

/-- Over a complete strictly Henselian DVR the characteristic-primary
specialization descends to an isomorphism on torsion-free inertia coinvariants.
The boundary may be empty: any auxiliary section chooses the Jacobian base
point, independently of the removed sections. -/
theorem characteristicPrimarySpecializationLinear_descendedOpen_bijective_of_sections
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
  let : Smooth c := SmoothOfRelativeDimension.smooth 1 c
  obtain ⟨B, hNonempty, hFiniteEtale⟩ := exists_finiteEtale_auxiliaryMark_of_smoothProper R c
  let : Nonempty B.subscheme := hNonempty
  let : IsFiniteEtale (B.subschemeι ≫ c) := hFiniteEtale
  exact characteristicPrimarySpecializationLinear_descendedOpen_bijective
    c i V p s ι hs M es js ys hys B h m hm hdisj hmarks hp

end AnabelianGeometry.WeightFiltration

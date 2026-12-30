/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import StacksFrontier.AlgebraicGeometry.FundamentalGroup.FiniteEtaleProperFiniteCase

public import Nyll.EtaleFundamentalGroups.GeometricFiber.ProperAbelJacobiPrimaryQuotient
public import Nyll.EtaleFundamentalGroups.Tame.CharacteristicPrimarySpecialization

/-! # The actual marked Abel–Jacobi map from a tame open curve -/

@[expose] public section

noncomputable section

attribute [local instance] AlgebraicGeometry.isEquivalence_finiteEtaleBaseChange_of_isIso

open AlgebraicGeometry AlgebraicGeometry.FiniteEtale AlgebraicCurve
open CategoryTheory CategoryTheory.Limits CategoryTheory.PreGaloisCategory
open EtaleFundamentalGroups.Tame GoodReductionJacobian NeronModelInfra
open GoodReductionJacobian.RelativeGroupLaw
open GoodReductionJacobian.RelativeGroupLaw.UnitMultiplication
open ProCGroups ProCGroups.Abelian

namespace AnabelianGeometry.GeometricFundamentalGroup

attribute [local instance] FiniteEtale.finiteEtaleOverCategory
  FiniteEtale.finiteEtaleHasPullbacksAlong FiniteEtale.finiteEtaleIsStableUnderBaseChangeAlong
attribute [local instance] CurveModel.isIntegral CurveModel.isProper CurveModel.smooth

section Valuation

variable {R K : Type} [CommRing R] [IsDomain R] [HenselianLocalRing R]
  [IsNoetherianRing R] [IsAdicComplete (IsLocalRing.maximalIdeal R) R]
  [IsAlgClosed (IsLocalRing.ResidueField R)] [Field K] [IsSepClosed K] [CharZero K] [Algebra R K]
  {C J : Scheme} (c : C ⟶ Spec (.of R)) [IsProper c] [SmoothOfRelativeDimension 1 c]
  [GeometricallyConnected c]
  {j : J ⟶ Spec (.of R)} [IsProper j] [Smooth j] [GeometricallyConnected j]
  (G : RelativeGroupLaw R j) (hc : G.IsCommutative)
  (V : ValuationSubring K) [Algebra R V] [IsScalarTower R V K]
  [Algebra R (IsLocalRing.ResidueField V)] [IsScalarTower R V (IsLocalRing.ResidueField V)]
  [Algebra (IsLocalRing.ResidueField R) (IsLocalRing.ResidueField V)]
  [IsScalarTower R (IsLocalRing.ResidueField R) (IsLocalRing.ResidueField V)]
  (mark : SchemeHomOver (𝟙 (Spec (.of R))) c)
  (aj : SchemeHomOver c j) (haj : mark.val ≫ aj.val = (G.one (𝟙 (Spec (.of R)))).val)
  (p : ℕ) [Fact p.Prime]

local notation "genericMark" => markedProperFiberPoint c mark (Spec.algebraMap R K)
local notation "genericUnit" => Subtype.val (RelativeGroupLaw.one
  (RelativeGroupLaw.baseChange (Spec.algebraMap R K) G) (𝟙 (Spec (CommRingCat.of K))))
local notation "genericAJ" => properFamilyFiberMap c j (Subtype.val aj) (Subtype.property aj)
  (Spec.algebraMap R K)

section Open

variable {Uη : Scheme} [IsIntegral Uη] [IsIntegral (Limits.pullback c (completeGenericBaseMap R K))]
  {L : Type} [Field L] [IsSepClosed L]
  (jη : Uη ⟶ Limits.pullback c (completeGenericBaseMap R K)) [IsOpenImmersion jη]
  (xη : Spec (.of L) ⟶ Uη) (yη : Spec (.of L) ⟶ Limits.pullback c (completeGenericBaseMap R K))
  (hη : xη ≫ jη = yη) (r : fiber yη ≅ fiber genericMark)

local notation "tameGenericGroup" => π₁ᵗ(pullback.snd c (completeGenericBaseMap R K), jη, xη)

include mark aj haj hη in
/-- The actual generic homomorphism from the tame open curve, through its
proper compactification and the original marked Abel–Jacobi map. -/
def tameGenericMarkedAbelJacobiHom
    (path : fiber yη ≅ fiber genericMark) : tameGenericGroup →ₜ* π₁ᵉᵗ(genericUnit) := by
  let e : π₁ᵉᵗ(xη) ≃ₜ* tameGenericGroup := by
    exact tameProjectionEquivOfCharZero (k := K) (U := Uη) (Ω := L)
      (Limits.pullback.snd c (completeGenericBaseMap R K)) jη xη
  let old : tameGenericGroup →ₜ* π₁ᵉᵗ(xη) := ContinuousMonoidHom.ofClass e.symm
  let q : π₁ᵉᵗ(xη) →ₜ* π₁ᵉᵗ(yη) := pointedFundamentalGroupHom jη xη yη hη
  let markChange : π₁ᵉᵗ(yη) →ₜ* π₁ᵉᵗ(genericMark) :=
    ContinuousMonoidHom.ofClass (continuousConjAut path)
  have hPoint : genericMark ≫ genericAJ = genericUnit :=
    markedProperFiberPoint_abelJacobi_eq_unit c mark (completeGenericBaseMap R K) G aj haj
  let a : π₁ᵉᵗ(genericMark) →ₜ* π₁ᵉᵗ(genericUnit) :=
    pointedFundamentalGroupHom genericAJ genericMark genericUnit hPoint
  let fromOpen : π₁ᵉᵗ(xη) →ₜ* π₁ᵉᵗ(genericUnit) := (a.comp markChange).comp q
  exact fromOpen.comp old

omit [IsDomain R] [HenselianLocalRing R] [IsNoetherianRing R]
  [IsAdicComplete (IsLocalRing.maximalIdeal R) R] [IsAlgClosed (IsLocalRing.ResidueField R)]
  [IsSepClosed K] [IsProper c] [GeometricallyConnected c] [IsProper j] [Smooth j]
  [GeometricallyConnected j] in
include haj hη in
/-- Evaluation of the actual tame marked Abel–Jacobi map on a geometric representative. -/
theorem tameGenericMarkedAbelJacobiHom_apply
    (path : fiber yη ≅ fiber genericMark) (γ : tameGenericGroup) :
    let old := (tameProjectionEquivOfCharZero (k := K) (Ω := L) (U := Uη)
      (Limits.pullback.snd c (completeGenericBaseMap R K)) jη xη).symm
    let q := pointedFundamentalGroupHom jη xη yη hη
    let a := pointedFundamentalGroupHom genericAJ genericMark genericUnit
      (markedProperFiberPoint_abelJacobi_eq_unit c mark (completeGenericBaseMap R K) G aj haj)
    (@tameGenericMarkedAbelJacobiHom R K _ _ _ _ C J c _ j G mark aj haj
      Uη _ _ L _ _ jη _ xη yη hη path) γ = a (path.conjAut (q (old γ))) := by
  rfl

omit [IsProper c] [IsDomain R] [HenselianLocalRing R] [IsNoetherianRing R]
  [IsAdicComplete (IsLocalRing.maximalIdeal R) R] [IsAlgClosed (IsLocalRing.ResidueField R)]
  [IsSepClosed K] [GeometricallyConnected c] [IsProper j] [Smooth j] [GeometricallyConnected j] in
include haj hη in
/-- A surjective Abel–Jacobi map on geometric fundamental groups remains
surjective after passing to the marked tame open curve. -/
theorem tameGenericMarkedAbelJacobiHom_surjective
    (path : fiber yη ≅ fiber genericMark)
    (h : Function.Surjective (fundamentalGroupHom genericAJ genericMark)) :
    Function.Surjective
      (@tameGenericMarkedAbelJacobiHom R K _ _ _ _ C J c _ j G mark aj haj
        Uη _ _ L _ _ jη _ xη yη hη path) := by
  let η := completeGenericBaseMap R K
  let : Smooth c := SmoothOfRelativeDimension.smooth 1 c
  let : Smooth (Limits.pullback.snd c η) := inferInstance
  let : IsIntegrallyClosed Γ(Spec (.of K), ⊤) :=
    IsIntegrallyClosed.of_equiv (Scheme.ΓSpecIso (.of K)).symm.commRingCatIsoToRingEquiv
  let : IsNormalIntegral (Limits.pullback c η : Scheme) :=
    IsNormalIntegral.of_stalks _
      (fun v => (Smooth.isDomain_and_isIntegrallyClosed_stalk (Limits.pullback.snd c η) v).2)
  let : IsLocallyNoetherian (Limits.pullback c η : Scheme) :=
    LocallyOfFiniteType.isLocallyNoetherian (Limits.pullback.snd c η)
  let e := (tameProjectionEquivOfCharZero (k := K) (Ω := L) (U := Uη)
    (Limits.pullback.snd c η) jη xη).symm
  let q : π₁ᵉᵗ(xη) →ₜ* π₁ᵉᵗ(yη) := pointedFundamentalGroupHom jη xη yη hη
  have hq : Function.Surjective q := by
    change Function.Surjective (pointedFundamentalGroupHom jη xη yη hη)
    subst yη
    exact fundamentalGroupHom_surjective_of_isOpenImmersion jη xη
  have hp : genericMark ≫ genericAJ = genericUnit :=
    markedProperFiberPoint_abelJacobi_eq_unit c mark η G aj haj
  have hs (z : Spec (.of K) ⟶ Limits.pullback j (Spec.algebraMap R K))
      (hz : genericMark ≫ genericAJ = z) :
      Function.Surjective (pointedFundamentalGroupHom genericAJ genericMark z hz) := by
    subst z
    exact h
  exact ((hs genericUnit hp).comp ((continuousConjAut path).surjective.comp hq)).comp e.surjective

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [CharP k p]
  (s : Spec (.of k) ⟶ Spec (.of R)) (ι : IsLocalRing.ResidueField R →+* k)
  (hs : s = Spec.map (CommRingCat.ofHom ι) ≫
    Spec.map (CommRingCat.ofHom (IsLocalRing.residue R)))
  {Uₛ : Scheme} [IsIntegral Uₛ] [IsNormalIntegral Uₛ] [IsLocallyNoetherian Uₛ]
  [IsNormalIntegral (Limits.pullback c (completeGenericBaseMap R K))]
  (M : CurveModel k F) [IsNormalIntegral M.C] (eₛ : M.C ≅ pullback c s)
  (jₛ : Uₛ ⟶ M.C) [IsOpenImmersion jₛ] [QuasiCompact jₛ] [QuasiSeparated jₛ]
  (yₛ : Spec (.of (SeparableClosure Uₛ.functionField)) ⟶ pullback c s)
  (hₛ : (characteristicPrimaryGenericPoint Uₛ ≫ jₛ) ≫ eₛ.hom = yₛ)
  (t : fiber (yη ≫ pullback.fst c (completeGenericBaseMap R K)) ≅
    fiber (yₛ ≫ pullback.fst c s))

omit [IsDomain R] [IsSepClosed K]
  [IsNoetherianRing R] [IsAdicComplete (IsLocalRing.maximalIdeal R) R]
  [IsNormalIntegral (Limits.pullback c (completeGenericBaseMap R K))] in
/-- The characteristic-primary compactification equivalence preserves
triviality of the actual proper specialized class. -/
theorem proper_primary_class_eq_one_of_tame_specialization
    (γ : tameGenericGroup)
    (hγ : characteristicPrimarySpecialization R c s ι hs
      (completeGenericBaseMap R K) jη xη M eₛ jₛ p
      yη yₛ hη hₛ t (AbelianProPQuotient.mk p tameGenericGroup γ) = 1) :
    let old := (tameProjectionEquivOfCharZero
      (pullback.snd c (completeGenericBaseMap R K)) jη xη).symm
    let q := pointedFundamentalGroupHom jη xη yη hη
    let sp := properCompleteGeometricSpecializationHom R c s ι hs
      (completeGenericBaseMap R K) yη yₛ t
    AbelianProPQuotient.mk p (π₁ᵉᵗ(yₛ)) (sp (q (old γ))) = 1 := by
  intro old q sp
  let zₛ := characteristicPrimaryGenericPoint Uₛ ≫ jₛ
  have hpoint : yₛ ≫ eₛ.inv = zₛ :=
    (congrArg (· ≫ eₛ.inv) hₛ.symm).trans
      ((Category.assoc zₛ eₛ.hom eₛ.inv).trans
        ((congrArg (zₛ ≫ ·) eₛ.hom_inv_id).trans (Category.comp_id zₛ)))
  let new := pointedFundamentalGroupHom eₛ.inv yₛ zₛ hpoint
  let E := tameCharacteristicPrimaryCompactificationEquiv M jₛ p
  let b := q (old γ)
  have hpresent : E.symm (AbelianProPQuotient.mk p _ (new (sp b))) = 1 := hγ
  have hnew : AbelianProPQuotient.mk p _ (new (sp b)) = 1 :=
    E.symm.injective (hpresent.trans E.symm.map_one.symm)
  let : (FiniteEtale.pullback eₛ.inv).IsEquivalence := by
    unfold AlgebraicGeometry.FiniteEtale.pullback
    infer_instance
  have : ConnectedSpace ↥(pullback c s) :=
    GeometricallyConnected.connectedSpace_of_subsingleton (pullback.snd c s)
  have hnewBij : Function.Bijective new :=
    pointedFundamentalGroupHom_bijective eₛ.inv yₛ zₛ hpoint
      (fundamentalGroupHom_bijective_of_pullback_isEquivalence eₛ.inv yₛ)
  let eNew := ProCGroups.ContinuousMulEquiv.ofBijectiveCompactToT2
    new.toMonoidHom new.continuous hnewBij
  let back := AbelianProPQuotient.map p
    (ContinuousMonoidHom.ofClass eNew.symm)
  have hback : back (AbelianProPQuotient.mk p _ (new (sp b))) =
      AbelianProPQuotient.mk p _ (sp b) := by
    change AbelianProPQuotient.mk p _ (eNew.symm (eNew (sp b))) = _
    rw [eNew.symm_apply_apply]
  exact hback.symm.trans ((congrArg back hnew).trans back.map_one)

end Open
end Valuation
end AnabelianGeometry.GeometricFundamentalGroup

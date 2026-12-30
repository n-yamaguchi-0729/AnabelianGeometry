/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Places.ValuationRings.OverDVR
public import Nyll.AlgebraicCurves.Divisors.Maps.Semilinear
public import Nyll.AlgebraicCurves.Divisors.Correspondences.Correspondences
public import Mathlib.FieldTheory.Galois.Basic
public import Nyll.AlgebraicCurves.Places.Restriction.RestrictEq
public import Nyll.AlgebraicCurves.Places.Restriction.AlgEquivSmulEqRestrictEq
public import Nyll.AlgebraicCurves.Places.Restriction.RestrictionComposition
public import Nyll.AlgebraicCurves.Places.Ramification.GaloisRestrictionIndices
public import Nyll.AlgebraicCurves.Places.Ramification.CardFiberOverMulRamificationIndexMulInertiaDeg
public import Nyll.ProCGroups.GroupTheory.MulActionNcardOrbitInterOrbitMulCard
public import Nyll.ProCGroups.GroupTheory.SubgroupEqMulIndexInfEq
public import Nyll.AlgebraicCurves.Places.Ramification.RamificationIndexComp
public import Nyll.AlgebraicCurves.Places.Ramification.InertiaDegAlongComp
public import Nyll.AlgebraicCurves.Divisors.Maps.Maps

/-!
# Local degree on a simultaneous fibre

Normalize each weight by the number of places over the base point in the
Galois extension. It becomes the degree of the intermediate field times the
number of lifts. Thus only unweighted orbit intersections remain.
-/

@[expose] public section

section ProofImplementation

namespace AlgebraicCurves.Places.Proofs.Place_sum_ramificationIndex_mul_inertiaDeg_bifiber

open _root_.AlgebraicCurve

namespace BifibreDev

attribute [local instance] Place.galoisPlaceAction

open MulAction

private theorem orbit_count {G X : Type*} [Group G] [Finite G] [MulAction G X]
    (H J : Subgroup G) (index : (H ⊓ J).index = H.index * J.index)
    (a b : X) (hb : b ∈ orbit G a) :
    (orbit H a ∩ orbit J b).ncard * (orbit G a).ncard =
      (orbit H a).ncard * (orbit J b).ncard := by
  let x : orbit G a := ⟨a, mem_orbit_self a⟩
  let y : orbit G a := ⟨b, hb⟩
  have image (S : Set (orbit G a)) : S.ncard = (Subtype.val '' S).ncard :=
    (Set.ncard_image_of_injective _ Subtype.val_injective).symm
  have count := ncard_orbit_inter_orbit_mul_card H J
    (Subgroup.exists_eq_mul_of_index_inf_eq H J index) x y
  rw [Nat.card_coe_set_eq, image (orbit H x ∩ orbit J y), image (orbit H x),
    image (orbit J y), Set.image_inter Subtype.val_injective, val_image_orbit_subgroup,
    val_image_orbit_subgroup] at count
  exact count

private theorem normalized_weight
    {K F L M : Type*} [Field K] [Field F] [Field L] [Field M]
    [Algebra K F] [Algebra K L] [Algebra K M] [Algebra F L] [Algebra L M] [Algebra F M]
    [IsScalarTower K F L] [IsScalarTower K F M] [IsScalarTower K L M] [IsScalarTower F L M]
    [FiniteDimensional F L] [FiniteDimensional L M] [FiniteDimensional F M]
    [IsGalois F M] [IsGalois L M] (v : Place K F) (w : Place K L)
    (P : Place K M) (base : P.restrict F = v) (mid : P.restrict L = w) :
    (v.fiberOver M).card * (w.ramificationIndex F * w.inertiaDeg F) =
      Module.finrank F L * (w.fiberOver M).card := by
  apply Nat.eq_of_mul_eq_mul_left (Module.finrank_pos (R := L) (M := M))
  rw [← mul_assoc _ (Module.finrank F L), mul_comm (Module.finrank L M) (Module.finrank F L),
    Module.finrank_mul_finrank,
    ← Place.card_fiberOver_mul_ramificationIndex_mul_inertiaDeg v P base,
    ← Place.card_fiberOver_mul_ramificationIndex_mul_inertiaDeg w P mid,
    P.ramificationIndex_eq_mul_ramificationIndex_restrict (F := F) (E := L),
    P.inertiaDeg_eq_mul_inertiaDeg_restrict (F := F) (E := L), mid]
  ac_rfl

theorem AlgebraicCurve.Place.sum_ramificationIndex_mul_inertiaDeg_bifiber
    {K F F₁ F₂ E M : Type*} [Field K] [Field F] [Field F₁] [Field F₂] [Field E] [Field M]
    [Algebra K F] [Algebra K F₁] [Algebra K F₂] [Algebra K E] [Algebra K M]
    [Algebra F F₁] [Algebra F F₂] [Algebra F E] [Algebra F M]
    [Algebra F₁ E] [Algebra F₂ E] [Algebra F₁ M] [Algebra F₂ M] [Algebra E M]
    [IsScalarTower K F F₁] [IsScalarTower K F F₂] [IsScalarTower K F E] [IsScalarTower K F M]
    [IsScalarTower K F₁ E] [IsScalarTower K F₂ E] [IsScalarTower K F₁ M] [IsScalarTower K F₂ M]
    [IsScalarTower K E M]
    [IsScalarTower F F₁ M] [IsScalarTower F F₂ M]
    [IsScalarTower F E M] [IsScalarTower F₁ E M] [IsScalarTower F₂ E M]
    [FiniteDimensional F F₁] [FiniteDimensional F F₂] [FiniteDimensional F E]
    [FiniteDimensional F₁ E] [FiniteDimensional F₂ E]
    [FiniteDimensional F M] [IsGalois F M]
    (hgen : Algebra.adjoin F (Set.range (algebraMap F₁ E) ∪ Set.range (algebraMap F₂ E)) = ⊤)
    (hLD : Module.finrank F E = Module.finrank F F₁ * Module.finrank F F₂)
    (v : Place K F) (w₁ : Place K F₁) (w₂ : Place K F₂)
    (hw₁ : w₁.restrict F = v) (hw₂ : w₂.restrict F = v)
    (T : Finset (Place K E)) (hT : ∀ W, W ∈ T ↔ W.restrict F₁ = w₁ ∧ W.restrict F₂ = w₂) :
    ∑ W ∈ T, W.ramificationIndex F * W.inertiaDeg F =
      (w₁.ramificationIndex F * w₁.inertiaDeg F) * (w₂.ramificationIndex F * w₂.inertiaDeg F) := by
  classical
  have : FiniteDimensional E M := Module.Finite.of_restrictScalars_finite F E M
  have : FiniteDimensional F₁ M := Module.Finite.of_restrictScalars_finite F F₁ M
  have : FiniteDimensional F₂ M := Module.Finite.of_restrictScalars_finite F F₂ M
  have : IsGalois E M := IsGalois.tower_top_of_isGalois F E M
  have : IsGalois F₁ M := IsGalois.tower_top_of_isGalois F F₁ M
  have : IsGalois F₂ M := IsGalois.tower_top_of_isGalois F F₂ M
  obtain ⟨a, left⟩ := Place.exists_restrict_eq (M := M) w₁
  obtain ⟨b, right⟩ := Place.exists_restrict_eq (M := M) w₂
  have over (P : Place K M) (h : P.restrict F₁ = w₁) : P.restrict F = v := by
    rw [← Place.restrict_restrict_eq_restrict (E := F₁), h, hw₁]
  have first := over a left
  have second : b.restrict F = v := by
    rw [← Place.restrict_restrict_eq_restrict (E := F₂), right, hw₂]
  let S := w₁.fiberOver M ∩ w₂.fiberOver M
  have fibers (P : Place K M) : P ∈ S ↔ P.restrict E ∈ T := by
    simp only [S, Finset.mem_inter, Place.mem_fiberOver, hT, Place.restrict_restrict_eq_restrict]
  have count : S.card = ∑ W ∈ T, (W.fiberOver M).card := by
    rw [Finset.card_eq_sum_card_fiberwise (s := S) (t := T) (f := fun P => P.restrict E)
      (fun P h => (fibers P).mp h)]
    refine Finset.sum_congr rfl fun W hW => congrArg Finset.card ?_
    ext P
    rw [Finset.mem_filter, Place.mem_fiberOver]
    exact ⟨And.right, fun eq => ⟨(fibers P).mpr (eq.symm ▸ hW), eq⟩⟩
  let C := (v.fiberOver M).card
  have total : C * (∑ W ∈ T, W.ramificationIndex F * W.inertiaDeg F) =
      Module.finrank F E * S.card := by
    rw [count, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun W mem => ?_
    obtain ⟨P, mid⟩ := Place.exists_restrict_eq (M := M) W
    have h : P.restrict F₁ = w₁ := by
      rw [← Place.restrict_restrict_eq_restrict (E := E), mid]
      exact ((hT W).mp mem).1
    exact normalized_weight v W P (over P h) mid
  have independent : S.card * C = (w₁.fiberOver M).card * (w₂.fiberOver M).card := by
    let H := (AlgEquiv.restrictScalarsHom F (S := F₁) (A := M)).range
    let J := (AlgEquiv.restrictScalarsHom F (S := F₂) (A := M)).range
    have index : (H ⊓ J).index = H.index * J.index := by
      unfold H J
      rw [AlgEquiv.inf_range_restrictScalarsHom_eq_of_adjoin_eq_top (M := M) hgen,
        AlgEquiv.index_range_restrictScalarsHom, AlgEquiv.index_range_restrictScalarsHom,
        AlgEquiv.index_range_restrictScalarsHom, hLD]
    have same : b ∈ orbit (M ≃ₐ[F] M) a := by
      rw [Place.orbit_galois_eq_fiberOver, Finset.mem_coe, Place.mem_fiberOver, first, second]
    have common := orbit_count H J index a b same
    unfold H J at common
    rw [Place.orbit_galois_eq_fiberOver, Place.orbit_restrictScalars_eq_fiberOver,
      Place.orbit_restrictScalars_eq_fiberOver, left, right, first, ← Finset.coe_inter] at common
    simpa only [Set.ncard_coe_finset] using common
  have pos : 0 < C := Finset.card_pos.mpr ⟨a, (Place.mem_fiberOver v).mpr first⟩
  apply Nat.eq_of_mul_eq_mul_left pos
  apply Nat.eq_of_mul_eq_mul_right pos
  rw [total, mul_assoc, independent, hLD, mul_mul_mul_comm (Module.finrank F F₁),
    ← normalized_weight v w₁ a first left, ← normalized_weight v w₂ b second right]
  ac_rfl

end BifibreDev

theorem _root_.AlgebraicCurve.Place.sum_ramificationIndex_mul_inertiaDeg_bifiber {K F F₁ F₂ E :
  Type*} (M : Type*) [Field K] [Field F] [Field F₁] [Field F₂] [Field E] [Field M] [Algebra K F]
  [Algebra K F₁] [Algebra K F₂] [Algebra K E] [Algebra K M] [Algebra F F₁] [Algebra F F₂] [Algebra
  F E] [Algebra F M] [Algebra F₁ E] [Algebra F₂ E] [Algebra F₁ M] [Algebra F₂ M] [Algebra E M]
  [IsScalarTower K F F₁] [IsScalarTower K F F₂] [IsScalarTower K F E] [IsScalarTower K F M]
  [IsScalarTower K F₁ E] [IsScalarTower K F₂ E] [IsScalarTower K F₁ M] [IsScalarTower K F₂ M]
  [IsScalarTower K E M] [IsScalarTower F F₁ M] [IsScalarTower F F₂ M] [IsScalarTower F E M]
  [IsScalarTower F₁ E M] [IsScalarTower F₂ E M] [FiniteDimensional F F₁] [FiniteDimensional F F₂]
  [FiniteDimensional F E] [FiniteDimensional F₁ E] [FiniteDimensional F₂ E] [FiniteDimensional F M]
  [IsGalois F M] (hgen : Algebra.adjoin F (Set.range (algebraMap F₁ E) ∪ Set.range (algebraMap F₂
  E)) = ⊤) (hLD : Module.finrank F E = Module.finrank F F₁ * Module.finrank F F₂) (v : Place K F)
  (w₁ : Place K F₁) (w₂ : Place K F₂) (hw₁ : w₁.restrict F = v) (hw₂ : w₂.restrict F = v) (T :
  Finset (Place K E)) (hT : ∀ W, W ∈ T ↔ W.restrict F₁ = w₁ ∧ W.restrict F₂ = w₂) :
    ∑ W ∈ T, W.ramificationIndex F * W.inertiaDeg F = (w₁.ramificationIndex F * w₁.inertiaDeg F) *
      (w₂.ramificationIndex F * w₂.inertiaDeg F) :=
  BifibreDev.AlgebraicCurve.Place.sum_ramificationIndex_mul_inertiaDeg_bifiber (M := M) hgen hLD v
    w₁ w₂ hw₁ hw₂ T hT
end AlgebraicCurves.Places.Proofs.Place_sum_ramificationIndex_mul_inertiaDeg_bifiber
end ProofImplementation

open _root_.AlgebraicCurve.Place in
attribute [-instance]
  instIsPrimeCenter
  instIsFractionRingIntegralClosureAt
  instIsTorsionFreeSubtypeMemValuationSubringToValuationSubringIntegralClosureAt
  instIsDedekindDomainIntegralClosureAt
  instFiniteSubtypeMemValuationSubringToValuationSubringIntegralClosureAt
  AlgebraicCurve.SemilinearAut.instDistribMulActionSubtypeProdRingAutMemSubgroupPic0
  AlgebraicCurve.SemilinearAut.instDistribMulActionSubtypeProdRingAutMemSubgroupDivisor
  AlgebraicCurve.Pic0.instModuleZModTorsion
  AlgebraicCurve.SemilinearAut.instSMulSubtypeProdRingAutMemSubgroupPlace
  AlgebraicCurve.SemilinearAut.instDistribMulActionTorsion
  AlgebraicCurve.SemilinearAut.instSMulSubtypeProdRingAutMemSubgroupPic0
  AlgebraicCurve.SemilinearAut.instSMulTorsion
  AlgebraicCurve.SemilinearAut.instMulActionSubtypeProdRingAutMemSubgroupPlace
  AlgebraicCurve.SemilinearAut.instSMulCommClassZModTorsion
  AlgebraicCurve.SemilinearAut.instMulSemiringActionSubtypeProdRingAutMemSubgroup
attribute [-simp] AlgebraicCurve.Place.placeOfPrime_toValuationSubring
  AlgebraicCurve.Place.mem_fiberOver AlgebraicCurve.Place.fiberEquiv_symm_apply
  AlgebraicCurve.Place.fiberEquiv_apply AlgebraicCurve.Place.centerHeightOneSpectrum_asIdeal
  AlgebraicCurve.SemilinearAut.toRingAut_inv AlgebraicCurve.SemilinearAut.smul_def
  AlgebraicCurve.SemilinearAut.smul_single AlgebraicCurve.SemilinearAut.smul_toValuationSubring
  AlgebraicCurve.SemilinearAut.baseAut_inv AlgebraicCurve.SemilinearAut.baseAut_ofAlgAut
  AlgebraicCurve.SemilinearAut.toRingAut_ofAlgAut AlgebraicCurve.SemilinearAut.toRingAut_one
  AlgebraicCurve.SemilinearAut.deg_smul AlgebraicCurve.SemilinearAut.degree_smul
  AlgebraicCurve.SemilinearAut.coe_degZeroSMulHom AlgebraicCurve.SemilinearAut.baseAut_mul
  AlgebraicCurve.SemilinearAut.coe_smulValuationSubringEquiv_apply
  AlgebraicCurve.SemilinearAut.baseAut_one AlgebraicCurve.SemilinearAut.ofAlgAut_smul
  AlgebraicCurve.SemilinearAut.coe_torsion_smul AlgebraicCurve.SemilinearAut.toRingAut_mul
  AlgebraicCurve.Divisor.degree_pushforwardAlong AlgebraicCurve.Pic0.coe_degZeroCorrespondence
  AlgebraicCurve.Place.mem_fiberAlong

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.Kummer.AdjoinRoot.KummerSignedSectionFrame
public import Nyll.JacobianVarieties.Generalized.RigidifiedDivisor
public import Nyll.JacobianVarieties.Generalized.RigidifiedPullback
public import Nyll.SchemeTheory.Modules.Tensor.TensorPowerSectionMaps
public import Nyll.SchemeTheory.Modules.Tensor.TensorPowerFrames
public import Nyll.SchemeTheory.Modules.Frames.IsFrameOnPullbackLocalSection
public import Nyll.SchemeTheory.Modules.Frames.FrameFromTrivialization
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.InvertibleIdealZeroSchemeIdealEqSpan

/-! # The signed local equation of a Cartier-root cover -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry MonoidalCategory Opposite Scheme.Modules TopologicalSpace
open AlgebraicGeometry.GeneralizedJacobian.RigidifiedLineBundle

namespace EtaleFundamentalGroups.Kummer

variable {X Y : Scheme.{u}} {L P Q : X.Modules} {n : ℕ}

/-- Pull back the actual signed power isomorphism, retaining the named tensor comparisons. -/
def pullbackSignedPowerIso (f : Y ⟶ X) (β : L.tensorPow n ⊗ Q ≅ P) :
    ((pullback f).obj L).tensorPow n ⊗ (pullback f).obj Q ≅ (pullback f).obj P :=
  ((pullbackTensorPowIso f L n).symm ⊗ᵢ Iso.refl ((pullback f).obj Q)) ≪≫
    (pullbackTensorObjIso f (L.tensorPow n) Q).symm ≪≫ (pullback f).mapIso β

/-- The signed isomorphism preserves the original product of the two pulled-back frames. -/
theorem pullbackSignedPowerIso_app_tensorPow (f : Y ⟶ X) (β : L.tensorPow n ⊗ Q ≅ P)
    {U : X.Opens} (s : Γ(L, U)) (q : Γ(Q, U)) :
    (pullbackSignedPowerIso f β).hom.app (f ⁻¹ᵁ U)
      (tensorSections (tensorPowSection (pullbackLocalSection f s) n) (pullbackLocalSection f q)) =
        pullbackLocalSection f (β.hom.app U (tensorSections (tensorPowSection s n) q)) := by
  let k := pullbackTensorObjIso f (L.tensorPow n) Q ≪≫
    (pullbackTensorPowIso f L n ⊗ᵢ Iso.refl ((pullback f).obj Q))
  let V := f ⁻¹ᵁ U
  let z := tensorSections (tensorPowSection s n) q
  let z' := tensorSections (tensorPowSection (pullbackLocalSection f s) n)
    (pullbackLocalSection f q)
  have hk : k.hom.app V (pullbackLocalSection f z) = z' := by
    change ((pullbackTensorPowIso f L n).hom ⊗ₘ (𝟙 ((pullback f).obj Q))).app V
      ((pullbackTensorObjIso f (L.tensorPow n) Q).hom.app V (pullbackLocalSection f z)) = z'
    rw [show (pullbackTensorObjIso f (L.tensorPow n) Q).hom.app V (pullbackLocalSection f z) =
      tensorSections (pullbackLocalSection f (tensorPowSection s n)) (pullbackLocalSection f q)
      from pullbackTensorObjIso_hom_app_pullbackLocalSection f _ q,
      tensorHom_app_tensorSections, pullbackTensorPowIso_hom_app_pullbackLocalSection,
      Hom.id_app]
    rfl
  have hk' : k.inv.app V z' = pullbackLocalSection f z := by
    rw [← hk]
    exact congrArg (fun t : (pullback f).obj (L.tensorPow n ⊗ Q) ⟶
      (pullback f).obj (L.tensorPow n ⊗ Q) ↦ t.app V (pullbackLocalSection f z)) k.hom_inv_id
  change ((pullback f).map β.hom).app V (k.inv.app V z') = _
  rw [hk']
  exact (pullbackLocalSection_app f β.hom z).symm

private theorem pullbackSection_app_unitSection (f : Y ⟶ X)
    (s : 𝟙_ X.Modules ⟶ P) (U : X.Opens) :
    (pullbackSection f s).app (f ⁻¹ᵁ U) (unitSection (f ⁻¹ᵁ U)) =
      pullbackLocalSection f (s.app U (unitSection U)) := by
  let U' := f ⁻¹ᵁ U
  let e := pullbackUnitIso f
  have he : e.hom.app U' (pullbackLocalSection f (unitSection U)) = unitSection U' := by
    change (pullbackUnitIso f).hom.app U' (pullbackLocalSection f (unitSection U)) = unitSection U'
    rw [pullbackUnitComparison]
    exact pullbackTensorUnitObjIso_hom_app_pullbackLocalSection_unitSection f U
  have he' : e.inv.app U' (unitSection U') = pullbackLocalSection f (unitSection U) := by
    rw [← he]
    exact congrArg (fun t : (pullback f).obj (𝟙_ X.Modules) ⟶ (pullback f).obj (𝟙_ X.Modules) ↦
      t.app U' (pullbackLocalSection f (unitSection U))) e.hom_inv_id
  change ((pullback f).map s).app U' (e.inv.app U' (unitSection U')) = _
  rw [he']
  exact (pullbackLocalSection_app f s _).symm

/-- The actual punctured radicand times the pulled-back coefficient of the positive
Cartier section equals the pulled-back coefficient of the negative Cartier section.
The frame of the positive factor is produced by the specified signed root isomorphism. -/
theorem signedPowerTrivialization_radicand_mul_pullbackCoefficient
    (f : Y ⟶ X) (β : L.tensorPow n ⊗ Q ≅ P)
    (hP : IsInvertible P) (hQ : IsInvertible Q)
    (σP : 𝟙_ X.Modules ⟶ P) (σQ : 𝟙_ X.Modules ⟶ Q)
    (avoidP : ∀ y : Y, f y ∉ (zeroSchemeIdeal σP).support)
    (avoidQ : ∀ y : Y, f y ∉ (zeroSchemeIdeal σQ).support)
    {U : X.Opens} (s : Γ(L, U)) (q : Γ(Q, U)) (hs : IsFrameOn s U) (hq : IsFrameOn q U)
    (bP bQ : Γ(X, U))
    (eqP : σP.app U (unitSection U) = bP • β.hom.app U (tensorSections (tensorPowSection s n) q))
    (eqQ : σQ.app U (unitSection U) = bQ • q) :
    let γ := pullbackSignedPowerIso f β
    let sP := (sectionRestrictionIso f hP σP avoidP).symm
    let sQ := (sectionRestrictionIso f hQ σQ avoidQ).symm
    let V := f ⁻¹ᵁ U
    let a := ofUnitSection V ((signedPowerTrivialization γ sP sQ).hom.app V
      (tensorPowSection (pullbackLocalSection f s) n))
    a * f.app U bP = f.app U bQ := by
  intro γ sP sQ V a
  let p := β.hom.app U (tensorSections (tensorPowSection s n) q)
  let p' := pullbackLocalSection f p
  let q' := pullbackLocalSection f q
  let z' := tensorPowSection (pullbackLocalSection f s) n
  have hFrame := ((hs.tensorPowSection_monoidalV2 n).tensorSections_monoidalV2 hq).map_iso β
  have hp : IsFrameOn p' V := hFrame.pullbackLocalSection f
  have hSp : sP.hom.app V (unitSection V) = f.app U bP • p' := by
    change (pullbackSection f σP).app V (unitSection V) = _
    rw [pullbackSection_app_unitSection, eqP, pullbackLocalSection_smul]
  have hSq : sQ.hom.app V (unitSection V) = f.app U bQ • q' := by
    change (pullbackSection f σQ).app V (unitSection V) = _
    rw [pullbackSection_app_unitSection, eqQ, pullbackLocalSection_smul]
  have h := signedPowerTrivialization_radicand_smul γ sP sQ (pullbackLocalSection f s)
  change γ.hom.app V (tensorSections z' (sQ.hom.app V (unitSection V))) =
    a • sP.hom.app V (unitSection V) at h
  rw [hSp, hSq, tensorSections_smul_right, Hom.app_smul, smul_smul,
    show γ.hom.app V (tensorSections z' q') = p' from
      pullbackSignedPowerIso_app_tensorPow f β s q] at h
  apply ((hp (le_refl V) (le_refl V)).injective)
  have hId : ((pullback f).obj P).presheaf.map (homOfLE (le_refl V)).op p' = p' := by
    rw [Subsingleton.elim (homOfLE (le_refl V)) (𝟙 V), op_id,
      ((pullback f).obj P).presheaf.map_id]
    rfl
  rw [hId]
  exact h.symm

/-- The same affine frame chart and its two actual Cartier generators can be
chosen through a specialization and its generization. -/
theorem exists_signedRootFrames_of_specializes
    (β : L.tensorPow n ⊗ Q ≅ P) (hL : IsInvertible L) (hP : IsInvertible P) (hQ : IsInvertible Q)
    (σP : 𝟙_ X.Modules ⟶ P) (σQ : 𝟙_ X.Modules ⟶ Q) {x y : X} (hxy : x ⤳ y) :
    ∃ (U : X.affineOpens) (s : Γ(L, U.1)) (q : Γ(Q, U.1)) (bP bQ : Γ(X, U.1)),
      x ∈ U.1 ∧ y ∈ U.1 ∧ IsFrameOn s U.1 ∧ IsFrameOn q U.1 ∧
      σP.app U.1 (unitSection U.1) =
        bP • β.hom.app U.1 (tensorSections (tensorPowSection s n) q) ∧
      σQ.app U.1 (unitSection U.1) = bQ • q ∧
      (zeroSchemeIdeal σP).ideal U = Ideal.span {bP} ∧
      (zeroSchemeIdeal σQ).ideal U = Ideal.span {bQ} := by
  obtain ⟨V, hyV, ⟨eV⟩⟩ := hL.exists_trivialization y
  obtain ⟨W, hyW, ⟨eW⟩⟩ := hQ.exists_trivialization y
  obtain ⟨U, hU, hyU, hUV⟩ := exists_isAffineOpen_mem_and_subset (X := X)
    (show y ∈ V ⊓ W from ⟨hyV, hyW⟩)
  obtain ⟨sV, hsV⟩ := exists_isFrameOn_of_pullback_iso_unit V eV
  obtain ⟨qW, hqW⟩ := exists_isFrameOn_of_pullback_iso_unit W eW
  let s := L.presheaf.map (homOfLE (hUV.trans inf_le_left)).op sV
  let q := Q.presheaf.map (homOfLE (hUV.trans inf_le_right)).op qW
  have hs : IsFrameOn s U := (hsV.map (homOfLE (hUV.trans inf_le_left))).mono
    (hUV.trans inf_le_left)
  have hq : IsFrameOn q U := (hqW.map (homOfLE (hUV.trans inf_le_right))).mono
    (hUV.trans inf_le_right)
  let p := β.hom.app U (tensorSections (tensorPowSection s n) q)
  have hp : IsFrameOn p U :=
    ((hs.tensorPowSection_monoidalV2 n).tensorSections_monoidalV2 hq).map_iso β
  have hId : homOfLE (le_refl U) = 𝟙 U := Subsingleton.elim _ _
  obtain ⟨bP, eqP⟩ := (hp (le_refl U) (le_refl U)).surjective (σP.app U (unitSection U))
  obtain ⟨bQ, eqQ⟩ := (hq (le_refl U) (le_refl U)).surjective (σQ.app U (unitSection U))
  rw [hId, op_id, P.presheaf.map_id] at eqP
  rw [hId, op_id, Q.presheaf.map_id] at eqQ
  change bP • p = σP.app U (unitSection U) at eqP
  change bQ • q = σQ.app U (unitSection U) at eqQ
  have hPgen := hP.ideal_zeroSchemeIdeal_eq_span_of_app_eq_smul p hp σP bP eqP.symm ⟨U, hU⟩ le_rfl
  have hQgen := hQ.ideal_zeroSchemeIdeal_eq_span_of_app_eq_smul q hq σQ bQ eqQ.symm ⟨U, hU⟩ le_rfl
  rw [hId, op_id, X.presheaf.map_id] at hPgen hQgen
  exact ⟨⟨U, hU⟩, s, q, bP, bQ, hxy.mem_open U.isOpen hyU, hyU, hs, hq,
    eqP.symm, eqQ.symm, hPgen, hQgen⟩

end EtaleFundamentalGroups.Kummer

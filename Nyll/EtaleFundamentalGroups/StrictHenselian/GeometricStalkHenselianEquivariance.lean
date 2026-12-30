/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.StrictHenselian.GeometricStalkChangeField
public import Nyll.EtaleFundamentalGroups.StrictHenselian.GeometricStalkHenselianMap
public import Nyll.EtaleFundamentalGroups.StrictHenselian.GeometricStalkSpecializationHomExt

/-! # Automorphisms of the geometric stalk and its henselian map -/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace EtaleFundamentalGroups.StrictHenselian

universe u

variable {R Ω : Type u} [CommRing R] [Field Ω] (φ : R →+* Ω)

local notation "s" => Spec.map (CommRingCat.ofHom φ)
local notation "D" => geometricStalk s

private theorem exists_stalkMap_of_fieldEndomorphism
    (δ : Ω →+* Ω) (ψ : R →+* Ω) (h : δ.comp φ = ψ) :
    ∃ F : D →+* geometricStalk (Spec.map (CommRingCat.ofHom ψ)),
      F.comp (geometricStalkStructureMap φ) = geometricStalkStructureMap ψ ∧
      ∀ a : D, geometricStalkEvaluation (Spec.map (CommRingCat.ofHom ψ)) (F a) =
        δ (geometricStalkEvaluation s a) := by
  subst ψ
  exact ⟨(geometricStalkChangeField φ δ).hom, geometricStalkChangeField_comp_structure φ δ,
    geometricStalkChangeField_evaluation_apply φ δ⟩

/-- Rigidity over the base and the residue point detects inverse stalk maps. -/
private theorem stalkMap_leftInverse (δ : Ω ≃+* Ω) (F G : D →+* D)
    (hF : F.comp (geometricStalkStructureMap φ) = geometricStalkStructureMap φ)
    (hG : G.comp (geometricStalkStructureMap φ) = geometricStalkStructureMap φ)
    (eF : ∀ a : D, geometricStalkEvaluation s (F a) = δ (geometricStalkEvaluation s a))
    (eG : ∀ a : D, geometricStalkEvaluation s (G a) = δ.symm (geometricStalkEvaluation s a)) :
    Function.LeftInverse G F := by
  have h : G.comp F = RingHom.id D := by
    apply geometricStalk_ringHom_ext_of_structure_residue φ (geometricStalkEvaluation s).hom
    · rw [RingHom.comp_assoc, hF, hG, RingHom.id_comp]
    · apply RingHom.ext
      intro a
      change geometricStalkEvaluation s (G (F a)) = geometricStalkEvaluation s a
      rw [eG, eF, δ.symm_apply_apply]
  exact fun a => RingHom.congr_fun h a

/-- An automorphism of the pointing field fixing its original coefficient map
acts on the actual geometric stalk and on its given residue evaluation. -/
theorem exists_geometricStalkRingEquiv_of_residueAutomorphism
    (δ : Ω ≃+* Ω) (hδ : δ.toRingHom.comp φ = φ) :
    ∃ E : D ≃+* D,
      (∀ r : R, E (geometricStalkStructureMap φ r) = geometricStalkStructureMap φ r) ∧
      ∀ x : D, geometricStalkEvaluation s (E x) = δ (geometricStalkEvaluation s x) := by
  have hδinv : δ.symm.toRingHom.comp φ = φ := by
    apply RingHom.ext
    intro a
    exact (congrArg δ.symm (RingHom.congr_fun hδ a)).symm.trans (δ.symm_apply_apply (φ a))
  obtain ⟨F, hF, eF⟩ := exists_stalkMap_of_fieldEndomorphism φ δ.toRingHom φ hδ
  obtain ⟨G, hG, eG⟩ := exists_stalkMap_of_fieldEndomorphism φ δ.symm.toRingHom φ hδinv
  have hleft := stalkMap_leftInverse φ δ F G hF hG eF eG
  have hright := stalkMap_leftInverse φ δ.symm G F hG hF eG eF
  exact ⟨RingEquiv.ofBijective F ⟨hleft.injective, fun a => ⟨G a, hright a⟩⟩,
    RingHom.congr_fun hF, eF⟩

end EtaleFundamentalGroups.StrictHenselian

open AlgebraicGeometry CategoryTheory IsLocalRing

namespace EtaleFundamentalGroups.StrictHenselian

universe u

variable {R S : Type u} [CommRing R] [CommRing S] [HenselianLocalRing S]
  [IsSepClosed (ResidueField S)] (f : R →+* S)

local notation "φ" => RingHom.comp (residue S) f
local notation "D" => geometricStalk (Spec.map (CommRingCat.ofHom φ))

omit [IsSepClosed (ResidueField S)] in
/-- The actual map into the henselian ring intertwines the lifted action of
a residue automorphism with the original automorphism of the target. -/
theorem exists_geometricStalkEquiv_intertwiningHenselian
    (τ : S ≃+* S) (δ : ResidueField S ≃+* ResidueField S)
    (hbase : τ.toRingHom.comp f = f)
    (hres : (residue S).comp τ.toRingHom = δ.toRingHom.comp (residue S)) :
    ∃ E : D ≃+* D,
      (∀ a : R, E (geometricStalkStructureMap φ a) = geometricStalkStructureMap φ a) ∧
      (∀ d : D, geometricStalkEvaluation (Spec.map (CommRingCat.ofHom φ)) (E d) =
        δ (geometricStalkEvaluation (Spec.map (CommRingCat.ofHom φ)) d)) ∧
      τ.toRingHom.comp (geometricStalkToHenselian f) =
        (geometricStalkToHenselian f).comp E.toRingHom := by
  have hδ : δ.toRingHom.comp φ = φ := by
    calc
      _ = (δ.toRingHom.comp (residue S)).comp f := (RingHom.comp_assoc _ _ _).symm
      _ = ((residue S).comp τ.toRingHom).comp f := congrArg (fun g => g.comp f) hres.symm
      _ = (residue S).comp (τ.toRingHom.comp f) := RingHom.comp_assoc _ _ _
      _ = _ := congrArg ((residue S).comp) hbase
  obtain ⟨E, hEbase, hEres⟩ :=
    exists_geometricStalkRingEquiv_of_residueAutomorphism φ δ hδ
  refine ⟨E, hEbase, hEres, ?_⟩
  let L := geometricStalkToHenselian f
  let s := geometricStalkStructureMap φ
  let r := geometricStalkEvaluation (Spec.map (CommRingCat.ofHom φ))
  have hL : L.comp s = f := geometricStalkToHenselian_comp_structure f
  have hLres : (residue S).comp L = r.hom := geometricStalkToHenselian_residue f
  apply geometricStalk_ringHom_ext_of_structure_residue φ (residue S)
  · apply RingHom.ext
    intro a
    change τ (L (s a)) = L (E (s a))
    have h := RingHom.congr_fun hL a
    exact (congrArg τ h).trans ((RingHom.congr_fun hbase a).trans
      (h.symm.trans (congrArg L (hEbase a).symm)))
  · apply RingHom.ext
    intro d
    change residue S (τ (L d)) = residue S (L (E d))
    have h := RingHom.congr_fun hres (L d)
    exact h.trans ((congrArg δ (RingHom.congr_fun hLres d)).trans
      ((hEres d).symm.trans (RingHom.congr_fun hLres (E d)).symm))

end EtaleFundamentalGroups.StrictHenselian

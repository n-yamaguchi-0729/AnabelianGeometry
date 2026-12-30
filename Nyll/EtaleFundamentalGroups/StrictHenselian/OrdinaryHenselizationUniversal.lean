/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.StrictHenselian.OrdinaryHenselization
public import StacksFrontier.RingTheory.Henselian.Henselization.Basic
public import StacksFrontier.RingTheory.HenselizationUniverse.Basic

/-!
# The universal property of the ordinary henselization

Stacks Tag 04GS constructs the unique local extension into a Henselian
target from ind-étaleness and the surjective residue map. The identification
of the source residue field with the original one recovers the evaluation
formula for the pointed colimit.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace EtaleFundamentalGroups.StrictHenselian

universe u

variable {A S : Type u} [CommRing A] [IsLocalRing A]
  [CommRing S] [HenselianLocalRing S] (f : A →+* S) [IsLocalHom f]

/-- The ordinary henselization satisfies its universal property among local
maps to Henselian local rings, with the original base map unchanged. -/
theorem ordinaryHenselization_existsUnique_lift :
    ∃! g : ordinaryHenselization A →+* S,
      IsLocalHom g ∧ g.comp (ordinaryHenselizationMap A) = f := by
  let H := ordinaryHenselization A
  let : Algebra A S := f.toAlgebra
  have : IsLocalHom (algebraMap A S) := inferInstanceAs (IsLocalHom f)
  have : IsLocalHom (algebraMap A H) := ordinaryHenselizationMap_isLocalHom A
  obtain ⟨l, hl, unique⟩ := StacksDraft.existsUnique_isLocalHom_of_indEtale
    (A := A) (B := H) (C := S)
    (IsLocalRing.IsHenselization.ind_etale (R := A) (Rh := H) (L := IsLocalRing.ResidueField A))
    (IsLocalRing.IsHenselization.residueField_map_bijective (R := A) (Rh := H)).surjective
  refine ⟨l.toRingHom, ⟨⟨hl.map_nonunit⟩, RingHom.ext l.commutes⟩, ?_⟩
  intro g hg
  let γ : H →ₐ[A] S := { __ := g, commutes' := RingHom.congr_fun hg.2 }
  exact congrArg (fun k : H →ₐ[A] S => k.toRingHom) (unique γ ⟨hg.1.map_nonunit⟩)

/-- The canonical local lift on the residue-pointed étale colimit. -/
def ordinaryHenselizationLift : ordinaryHenselization A →+* S :=
  (ordinaryHenselization_existsUnique_lift f).exists.choose

instance ordinaryHenselizationLift_isLocalHom :
    IsLocalHom (ordinaryHenselizationLift f) :=
  (ordinaryHenselization_existsUnique_lift f).exists.choose_spec.1

/-- The universal map extends the specified original local ring map. -/
theorem ordinaryHenselizationLift_comp_map :
    (ordinaryHenselizationLift f).comp (ordinaryHenselizationMap A) = f :=
  (ordinaryHenselization_existsUnique_lift f).exists.choose_spec.2

/-- Localness and the original base map determine the residue of every map
out of the ordinary henselization. -/
theorem ordinaryHenselization_localMap_residue
    (g : ordinaryHenselization A →+* S) [IsLocalHom g]
    (hg : g.comp (ordinaryHenselizationMap A) = f) :
    (IsLocalRing.residue S).comp g = (IsLocalRing.ResidueField.map f).comp
      (geometricStalkEvaluation
        (Spec.map (CommRingCat.ofHom (IsLocalRing.residue A)))).hom := by
  let H := ordinaryHenselization A
  have : IsLocalHom (algebraMap A H) := ordinaryHenselizationMap_isLocalHom A
  apply RingHom.ext
  intro a
  obtain ⟨x, hx⟩ := (IsLocalRing.IsHenselization.residueField_map_bijective
    (R := A) (Rh := H)).surjective (IsLocalRing.residue H a)
  obtain ⟨r, rfl⟩ := IsLocalRing.residue_surjective (R := A) x
  change IsLocalRing.residue H (ordinaryHenselizationMap A r) = IsLocalRing.residue H a at hx
  change IsLocalRing.ResidueField.map g (IsLocalRing.residue H a) =
    IsLocalRing.ResidueField.map f (ordinaryHenselizationResidueEquiv A (IsLocalRing.residue H a))
  rw [← hx, ordinaryHenselizationResidueEquiv_map_residue]
  exact congrArg (IsLocalRing.residue S) (RingHom.congr_fun hg r)

/-- A local extension agrees with the canonical lift. -/
theorem ordinaryHenselizationLift_unique
    (g : ordinaryHenselization A →+* S) [IsLocalHom g]
    (hg : g.comp (ordinaryHenselizationMap A) = f) :
    g = ordinaryHenselizationLift f :=
  (ordinaryHenselization_existsUnique_lift f).unique ⟨inferInstance, hg⟩
    ⟨inferInstance, ordinaryHenselizationLift_comp_map f⟩

end EtaleFundamentalGroups.StrictHenselian

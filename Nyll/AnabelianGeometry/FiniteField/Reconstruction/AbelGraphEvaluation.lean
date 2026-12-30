/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelTangentCoordinates

/-! # Evaluation of regular functions along the graph of a tangent vector -/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits NeronModelInfra

namespace AlgebraicGeometry.RelPicard

open Scheme.TwoAffineOpenCover

universe u

/-- On an affine chart containing the section, the affine ideal of its image
is the kernel of the original marked evaluation map. -/
theorem ideal_ker_affine_section {R : Type u} [CommRing R] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of R)) (s : Spec (.of R) ⟶ X) [QuasiCompact s]
    (e : s ≫ f = 𝟙 _) (U : X.affineOpens) (h : ⊤ ≤ s ⁻¹ᵁ U.val) :
    s.ker.ideal U = RingHom.ker
      (let _ := algebraOfHom f U.val
       (affineMarkedSectionEvaluation f s e U.val h).toRingHom) := by
  have : IsIso (homOfLE h) := by
    rw [Subsingleton.elim (homOfLE h) (eqToHom (top_unique h).symm)]
    infer_instance
  let b := (Spec (.of R)).presheaf.map (homOfLE h).op ≫ (Scheme.ΓSpecIso (.of R)).hom
  have hi : Function.Injective b.hom := (ConcreteCategory.bijective_of_isIso b).injective
  rw [Scheme.Hom.ker_apply]
  exact (RingHom.ker_comp_of_injective (s.app U.val).hom hi).symm

variable {K : Type u} [Field K] {C : Scheme.{u}} {c : C ⟶ Spec (.of K)}
  (x : SchemeHomOver (𝟙 (Spec (.of K))) c) {U : C.Opens}
  (hu : IsAffineOpen U) (hx : ⊤ ≤ x.val ⁻¹ᵁ U) (v : TangentPoints c x.val K)

local notation "p" => pullback.fst c (specMap K (DualNumber K))
local notation "q" => pullback.snd c (specMap K (DualNumber K))
local notation "j" => graphOver c v.val (g := specMap K (DualNumber K)) (And.left v.property)

include hx in
theorem tangent_graph_inside : ⊤ ≤ j ⁻¹ᵁ (p ⁻¹ᵁ U) := by
  rw [← Scheme.Hom.comp_preimage, graphOver_fst]
  exact tangent_inside v hx

/-- Restriction along the graph after pullback from the curve is evaluation on the vector. -/
theorem tangent_graph_evaluation (a : Γ(C, U)) :
    affineMarkedSectionEvaluation q j (graphOver_snd _ _ _) (p ⁻¹ᵁ U)
      (tangent_graph_inside x hx v) (((p).app U).hom a) =
      (tangentCoordinates x hu hx v).val a := by
  have eq : (p).app U ≫ (j).appLE (p ⁻¹ᵁ U) ⊤ (tangent_graph_inside x hx v) =
      v.val.appLE U ⊤ (tangent_inside v hx) := by
    rw [Scheme.Hom.app_eq_appLE]
    exact ((j).appLE_comp_appLE p U _ _ le_rfl _).trans
      (Scheme.Hom.appLE_congr_hom (graphOver_fst c v.val v.property.1) U ⊤ _ _)
  let γ := (Scheme.ΓSpecIso (.of (DualNumber K))).hom
  exact ConcreteCategory.congr_hom (congrArg (· ≫ γ) eq) a

end AlgebraicGeometry.RelPicard

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Geometry.AbelianSchemes.GroupLaw.MultiplicationMorphisms
public import Nyll.SchemeTheory.GroupSchemes.RelativeGroupLaw.AlgebraicPoints
public import Nyll.SchemeTheory.GroupSchemes.RelativeGroupLaw.SectionTranslation

/-! # Scheme morphisms in additive coordinates on the group of sections -/

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NeronModelInfra

namespace GoodReductionJacobian.RelativeGroupLaw

universe u v

variable {R : Type u} [CommRing R] {J : Scheme.{u}} {j : J ⟶ Spec (.of R)}
  (G : RelativeGroupLaw R j)

private theorem inv_cast_section {s t : Spec (.of R) ⟶ Spec (.of R)}
    (h : s = t) (x : SchemeHomOver s j) :
    G.inv t (SchemeHomOver.castBase h x) = SchemeHomOver.castBase h (G.inv s x) := by
  cases h
  rfl

private theorem inv_section_eval (x : SchemeHomOver (𝟙 (Spec (.of R))) j) :
    (G.inv (𝟙 _) x).val = x.val ≫ (G.inv j idPoint).val := by
  have h := G.inv_natural j (𝟙 _) x.val x.property idPoint
  have he : GoodReductionJacobian.schemeHomOverComp x.val x.property idPoint = x := by
    apply Subtype.ext
    exact Category.comp_id _
  rw [he] at h
  exact (congrArg Subtype.val h).symm

/-- In additive coordinates on the group of sections, realize addition by the
multiplication morphism on the fibre product, negation by inversion, and every
translation by a base-linear automorphism. The identification with the original
algebraic points preserves the underlying morphisms. -/
theorem exists_sectionCoordinates
    {A : Type v} [AddCommGroup A] (hc : G.IsCommutative) (a : A ≃+ G.AlgPoints hc R) :
    ∃ (e : A ≃ SchemeHomOver (𝟙 (Spec (.of R))) j)
      (add : pullback j j ⟶ J) (neg : J ⟶ J),
      (∀ u, (e u).val = (AlgPoints.toPoint (a u)).val) ∧
      add ≫ j = pullback.fst j j ≫ j ∧ neg ≫ j = j ∧
      (∀ u v : A, (e (u + v)).val =
        pullback.lift (e u).val (e v).val ((e u).property.trans (e v).property.symm) ≫ add) ∧
      (∀ u : A, (e (-u)).val = (e u).val ≫ neg) ∧
      ∀ b : A, ∃ τ : J ≅ J, τ.hom ≫ j = j ∧
        ∀ u : A, (e (u + b)).val = (e u).val ≫ τ.hom := by
  let t := Spec.map (CommRingCat.ofHom (algebraMap R R))
  have ht : t = 𝟙 (Spec (.of R)) := by
    change Spec.map (CommRingCat.ofHom (RingHom.id R)) = _
    rw [CommRingCat.ofHom_id, Spec.map_id]
  let c : SchemeHomOver t j ≃ SchemeHomOver (𝟙 (Spec (.of R))) j :=
    { toFun := SchemeHomOver.castBase ht
      invFun := SchemeHomOver.castBase ht.symm
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let e := a.toEquiv.trans ((AlgPoints.equivPoint (L := G) (hc := hc) (T := R)).trans c)
  have he (u : A) : e u = SchemeHomOver.castBase ht (AlgPoints.toPoint (a u)) := rfl
  have heAdd (u v : A) : e (u + v) = G.mul (𝟙 _) (e u) (e v) := by
    rw [he, he, he, map_add, AlgPoints.toPoint_add, G.mul_castBase]
  have heNeg (u : A) : e (-u) = G.inv (𝟙 _) (e u) := by
    rw [he, he, map_neg, AlgPoints.toPoint_neg, G.inv_cast_section]
  refine ⟨e, G.mulRight j idPoint, (G.inv j idPoint).val, fun _ => rfl, ?_,
    (G.inv j idPoint).property, ?_, ?_, ?_⟩
  · exact (G.mulRight_over j idPoint).trans pullback.condition.symm
  · intro u v
    rw [heAdd]
    exact (G.pullback_lift_comp_mulRight_idPoint (𝟙 _) (e u) (e v)).symm
  · intro u
    rw [heNeg]
    exact G.inv_section_eval (e u)
  · intro b
    refine ⟨asIso (G.sectionTranslation (e b)).val, (G.sectionTranslation (e b)).property, ?_⟩
    intro u
    have hb : sectionPoint (e b) (𝟙 _) = e b := Subtype.ext (Category.id_comp _)
    have h := G.sectionTranslation_apply (e b) (e u)
    rw [hb, ← heAdd] at h
    exact (congrArg Subtype.val h).symm

end GoodReductionJacobian.RelativeGroupLaw

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelFiniteTangent
public import Nyll.SchemeTheory.Morphisms.PointFibreNeighbourhood

/-! # Finiteness of a proper fiber with trivial tangent kernels -/

public section

universe u

open CategoryTheory CategoryTheory.Limits NeronModelInfra

namespace AlgebraicGeometry.PointFibre

variable {K : Type u} [Field K] {X Y : Scheme.{u}}
  (s : X ⟶ Spec (.of K)) {t : Y ⟶ Spec (.of K)} (f : X ⟶ Y)
  (hf : f ≫ t = s) (y : SchemeHomOver (𝟙 (Spec (.of K))) t)

/-- Every point of the scheme fiber gives a point in the set-theoretic fiber. -/
private noncomputable def ofPullback (hf : f ≫ t = s)
    (x : SchemeHomOver (𝟙 (Spec (.of K))) (pullback.snd f y.val)) : Points s f y := by
  have he : (x.val ≫ pullback.fst f y.val) ≫ f = y.val := by
    rw [Category.assoc, pullback.condition, ← Category.assoc, x.property, Category.id_comp]
  exact ⟨⟨x.val ≫ pullback.fst f y.val, by rw [← hf, ← Category.assoc, he, y.property]⟩, he⟩

include hf in
/-- Vanishing of the tangent kernel at every point of this fiber implies
finiteness of the whole set of rational points in it. -/
theorem finite_of_trivial_fibre_tangents [IsProper s] [IsSeparated t]
    (h : ∀ x : Points s f y, ∀ v : TangentPoints s x.val.val K,
      v.val ≫ f = SquareZero.toBase K K ≫ (x.val.val ≫ f) →
      v.val = SquareZero.toBase K K ≫ x.val.val) :
    Finite (Points s f y) := by
  have : IsProper (f ≫ t) := hf.symm ▸ (inferInstance : IsProper s)
  have : IsProper f := IsProper.of_comp f t
  have : IsLocallyNoetherian (pullback f y.val) :=
    LocallyOfFiniteType.isLocallyNoetherian (pullback.snd f y.val)
  have : CompactSpace ↥(pullback f y.val : Scheme.{u}) :=
    QuasiCompact.compactSpace_of_compactSpace (pullback.snd f y.val)
  have : Finite (SchemeHomOver (𝟙 (Spec (.of K))) (pullback.snd f y.val)) := by
    apply finite_of_trivial_tangents
    intro z v
    let x := ofPullback s f y hf z
    have he : (v.val ≫ pullback.fst f y.val) ≫ f = SquareZero.toBase K K ≫ y.val := by
      rw [Category.assoc, pullback.condition, ← Category.assoc, v.property.1]
    let w : TangentPoints s x.val.val K :=
      ⟨v.val ≫ pullback.fst f y.val,
        by rw [← hf, ← Category.assoc, he, Category.assoc, y.property, Category.comp_id],
        by rw [← Category.assoc, v.property.2]; rfl⟩
    have hw := h x w (by rw [x.property]; exact he)
    apply pullback.hom_ext
    · rw [Category.assoc]
      exact hw
    · rw [Category.assoc, z.property, Category.comp_id, v.property.1]
  apply Finite.of_surjective (ofPullback s f y hf)
  intro x
  let z := pullback.lift x.val.val (𝟙 (Spec (.of K)))
    (x.property.trans (Category.id_comp y.val).symm)
  refine ⟨⟨z, pullback.lift_snd _ _ _⟩, ?_⟩
  apply Subtype.ext
  apply Subtype.ext
  exact pullback.lift_fst _ _ _

end AlgebraicGeometry.PointFibre

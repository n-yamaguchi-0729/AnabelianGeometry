/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.FiniteProperPointRelation
public import Nyll.AnabelianGeometry.FunctionField.GraphModelProjection

/-! # Pulling the closed image of a point sum back to a proper curve -/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicCurve NeronModelInfra Filter
open AnabelianGeometry.FunctionField

namespace AnabelianGeometry.FiniteField

universe u

variable {K F : Type u} [Field K] [IsAlgClosed K] [Field F] [Algebra K F]
  {J : Scheme.{u}} {j : J ⟶ Spec (.of K)} {A : Type*}
  (M : CurveModel K F) (e : A ≃ SchemeHomOver (𝟙 (Spec (.of K))) j)

private theorem diagonal_proper_relation (a : Place K F → A)
    (ha : ∃ f : M.C ⟶ J, f ≫ j = M.toBase ∧
      ∀ P, (e (a P)).val = (M.pointEquivPlace.symm P).val ≫ f) :
    FiniteProperPointRelation e e (fun x y => ∃ P Q, P = Q ∧ a P = x ∧ a Q = y) := by
  obtain ⟨f, hf, ha⟩ := ha
  let R (x y : A) := ∃ P Q, P = Q ∧ a P = x ∧ a Q = y
  refine ⟨{R}, Set.finite_singleton _, ?_, ?_⟩
  · intro r hr
    rw [Set.mem_singleton_iff.mp hr]
    refine ⟨M.C, M.toBase, M.isProper, f, f, hf, hf, fun x y => ?_⟩
    constructor
    · rintro ⟨P, Q, h, rfl, rfl⟩
      subst Q
      exact ⟨M.pointEquivPlace.symm P, (ha P).symm, (ha P).symm⟩
    · rintro ⟨t, ht, ht'⟩
      refine ⟨M.pointEquivPlace t, M.pointEquivPlace t, rfl, ?_, ?_⟩
      · apply e.injective
        apply Subtype.ext
        rw [ha, Equiv.symm_apply_apply, ht]
      · apply e.injective
        apply Subtype.ext
        rw [ha, Equiv.symm_apply_apply, ht']
  · intro x y
    exact ⟨fun h => ⟨R, rfl, h⟩, by
      rintro ⟨r, hr, h⟩
      rw [Set.mem_singleton_iff.mp hr] at h
      exact h⟩

variable [AddCommGroup A] [IsSeparated j]

/-- For a morphism from a proper integral curve, membership in the image
of a fixed point sum at infinitely many places implies membership everywhere. -/
theorem point_sum_of_frequently (a b : Place K F → A)
    (ha : ∃ f : M.C ⟶ J, f ≫ j = M.toBase ∧
      ∀ P, (e (a P)).val = (M.pointEquivPlace.symm P).val ≫ f)
    (hb : ∃ f : M.C ⟶ J, f ≫ j = M.toBase ∧
      ∀ P, (e (b P)).val = (M.pointEquivPlace.symm P).val ≫ f)
    (add : pullback j j ⟶ J) (hadd : add ≫ j = pullback.fst j j ≫ j)
    (hAdd : ∀ x y : A, (e (x + y)).val =
      pullback.lift (e x).val (e y).val ((e x).property.trans (e y).property.symm) ≫ add)
    (d : ℕ) (h : ∃ᶠ P in cofinite, ∃ t : Fin d → Place K F, ∑ i, a (t i) = b P) :
    ∀ P, ∃ t : Fin d → Place K F, ∑ i, a (t i) = b P := by
  have hr := (diagonal_proper_relation M e a ha).correspondenceSum add add hadd hadd hAdd hAdd d
  obtain ⟨Z, hz, he⟩ := hr.closed
  obtain ⟨f, hf, hb⟩ := hb
  let v := pullback.lift f f (hf.trans hf.symm)
  have hv (P) : (M.pointEquivPlace.symm P).val ≫ v =
      pullback.lift (e (b P)).val (e (b P)).val
        ((e (b P)).property.trans (e (b P)).property.symm) := by
    unfold v
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst, hb]
    · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd, hb]
  have hall := closed_of_frequently_model_point M (hz.preimage v.continuous) (h.mono (by
    rintro P ⟨t, ht⟩
    have hp := (he (b P) (b P)).mp ⟨t, t, fun _ => rfl, ht, ht⟩
    rw [← hv] at hp
    exact hp))
  intro P
  have hp := he (b P) (b P)
  rw [← hv] at hp
  obtain ⟨t, _, _, ht, _⟩ := hp.mpr
    (hall ((M.pointEquivPlace.symm P).val (IsLocalRing.closedPoint K)))
  exact ⟨t, ht⟩

end AnabelianGeometry.FiniteField

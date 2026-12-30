/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelPairParameters
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.FiniteProperPointRelation

/-!
# Filling the exceptional pairs of a generically algebraic correspondence

The covering curves account for all but finitely many pairs of the graph.
Add the exceptional pairs as singletons before taking sums.
-/

public section

open AlgebraicCurve AlgebraicGeometry CategoryTheory NeronModelInfra Filter
open AnabelianGeometry.FunctionField

namespace AnabelianGeometry.FiniteField

universe u

variable {K F G : Type u} [Field K] [IsAlgClosed K]
  [Field F] [Algebra K F] [Field G] [Algebra K G]
  {J H : Scheme.{u}} {j : J ⟶ Spec (.of K)} {h : H ⟶ Spec (.of K)}
  {A B : Type*} [AddCommGroup A] [AddCommGroup B]

/-- A finite cover of the graph, even with finite exceptions, suffices
for a finite-fiber relation whose two Abel images are a finite union of
proper images. -/
theorem exists_finite_correspondence_of_covered (M : CurveModel K F) (N : CurveModel K G)
    (a : A ≃ SchemeHomOver (𝟙 (Spec (.of K))) j)
    (b : B ≃ SchemeHomOver (𝟙 (Spec (.of K))) h)
    (x : Place K F → A) (y : Place K G → B)
    (hx : ∀ u, ∃ p : M.C ⟶ J, p ≫ j = M.toBase ∧ ∀ P : Place K F,
      (a (u + x P)).val = (M.pointEquivPlace.symm P).val ≫ p)
    (hy : ∀ v, ∃ q : N.C ⟶ H, q ≫ h = N.toBase ∧ ∀ Q : Place K G,
      (b (v + y Q)).val = (N.pointEquivPlace.symm Q).val ≫ q)
    (e : Place K F ≃ Place K G) (he : CoveredByCorrespondences e) :
    ∃ R : Place K F → Place K G → Prop, (∀ P, {Q | R P Q}.Finite) ∧ (∀ P, R P (e P)) ∧
      FiniteProperPointRelation a b (fun u v => ∃ P Q, R P Q ∧ x P = u ∧ y Q = v) := by
  classical
  obtain ⟨L, _, _, _, _, ι, _, f, g, hf, hg, hfin, hgin, -, -, hcov⟩ := he
  obtain ⟨T⟩ := nonempty_model_of_curve K L
  let F₀ (W : Place K L) := W.restrictAlong f hf
  let G₀ (i : ι) (W : Place K L) := W.restrictAlong (g i) (hg i)
  let C (P : Place K F) (Q : Place K G) := ∃ i W, F₀ W = P ∧ G₀ i W = Q
  let E := {P | ¬ C P (e P)}
  have he : E.Finite := hcov
  have : Finite E := he.to_subtype
  let R (P : Place K F) (Q : Place K G) := C P Q ∨ P ∈ E ∧ e P = Q
  refine ⟨R, ?_, ?_, ?_⟩
  · intro P
    have hW : {W | F₀ W = P}.Finite := by
      refine (Place.fiberAlong f hf P).finite_toSet.subset ?_
      exact fun _ h => Place.mem_fiberAlong.mpr h
    have hu := Set.finite_iUnion fun i => hW.image (G₀ i)
    refine (hu.union (Set.finite_singleton (e P))).subset ?_
    rintro Q (⟨i, W, hw, hq⟩ | ⟨_, rfl⟩)
    · exact Or.inl (Set.mem_iUnion.mpr ⟨i, W, hw, hq⟩)
    · exact Or.inr rfl
  · intro P
    exact (Classical.em (C P (e P))).imp_right fun hn => ⟨hn, rfl⟩
  · let S : ι ⊕ E → A → B → Prop := Sum.elim
      (fun i u v => ∃ W, x (F₀ W) = u ∧ y (G₀ i W) = v)
      (fun P u v => u = x P.val ∧ v = y (e P.val))
    apply finiteProperPointRelation_of_finite_family S
    · rintro (i | P)
      · exact properPointRelation_of_common_cover M N T a b x y hx hy f (g i)
          hf (hg i) hfin (hgin i)
      · exact properPointRelation_singleton a b (x P.val) (y (e P.val))
    · intro u v
      constructor
      · rintro ⟨P, Q, h, rfl, rfl⟩
        rcases h with ⟨i, W, rfl, rfl⟩ | ⟨hP, rfl⟩
        · exact ⟨Sum.inl i, W, rfl, rfl⟩
        · exact ⟨Sum.inr ⟨P, hP⟩, rfl, rfl⟩
      · rintro ⟨i | P, h⟩
        · obtain ⟨W, hu, hv⟩ := h
          exact ⟨_, _, Or.inl ⟨i, W, rfl, rfl⟩, hu, hv⟩
        · exact ⟨P.val, e P.val, Or.inr ⟨P.property, rfl⟩, h.1.symm, h.2.symm⟩

end AnabelianGeometry.FiniteField

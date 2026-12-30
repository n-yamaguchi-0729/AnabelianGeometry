/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelFiniteCorrespondence
public import Nyll.AnabelianGeometry.FunctionField.PlacePairAbelMorphism

/-!
# A finite set of discrepancies on any correspondence meeting an Abel graph

If an Abel graph admits a finite algebraic cover, take its image under addition
of tuples. The image contains the graph on the two full groups of points.
Pulling back the image by arbitrary translates of the two Abel morphisms gives
closed conditions on pairs of places. A single finite fiber suffices to bound
the differences on every curve on which these conditions persist.
-/

public section

open AlgebraicCurve AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open NeronModelInfra Filter AnabelianGeometry.FunctionField

namespace AnabelianGeometry.FiniteField

universe u

variable {K F G L : Type u} [Field K] [IsAlgClosed K]
  [Field F] [Algebra K F] [Field G] [Algebra K G] [Field L] [Algebra K L]
  [IsCurveOver K L] [Algebra.EssFiniteType K L]
  {J H : Scheme.{u}} {j : J ⟶ Spec (.of K)} {h : H ⟶ Spec (.of K)}
  [IsSeparated j] [IsSeparated h]
  {A B : Type*} [AddCommGroup A] [AddCommGroup B]
  (M : CurveModel K F) (N : CurveModel K G)
  (a : A ≃ SchemeHomOver (𝟙 (Spec (.of K))) j)
  (b : B ≃ SchemeHomOver (𝟙 (Spec (.of K))) h)
  (x : Place K F → A) (y : Place K G → B)
  (hx : ∀ u, ∃ p : M.C ⟶ J, p ≫ j = M.toBase ∧ ∀ P : Place K F,
    (a (u + x P)).val = (M.pointEquivPlace.symm P).val ≫ p)
  (hy : ∀ v, ∃ q : N.C ⟶ H, q ≫ h = N.toBase ∧ ∀ Q : Place K G,
    (b (v + y Q)).val = (N.pointEquivPlace.symm Q).val ≫ q)

include M N hx hy in
private theorem relation_of_frequently_translated {S : A → B → Prop}
    (hS : FiniteProperPointRelation a b S) (u : A) (v : B)
    (f : F →ₐ[K] L) (g : G →ₐ[K] L)
    (hf : f.toRingHom.IsIntegral) (hg : g.toRingHom.IsIntegral)
    (hfin : FiniteAlong K f) (hgin : FiniteAlong K g)
    (he : ∃ᶠ W : Place K L in cofinite,
      S (u + x (W.restrictAlong f hf)) (v + y (W.restrictAlong g hg))) :
    ∀ W : Place K L, S (u + x (W.restrictAlong f hf)) (v + y (W.restrictAlong g hg)) := by
  obtain ⟨Z, hz, hr⟩ := hS.closed
  obtain ⟨t, ht⟩ := exists_placePair_translatedAbelMorphism M N j h a b x y hx hy u v
  have hpair (P : Place K F) (Q : Place K G) : S (u + x P) (v + y Q) ↔
      placePair M N P Q (IsLocalRing.closedPoint K) ∈ t ⁻¹' Z := by
    rw [hr, ← ht]
    rfl
  have hall := closed_of_frequently_placePair M N f g hf hg hfin hgin
    (hz.preimage t.continuous) (he.mono fun W hw => (hpair _ _).mp hw)
  exact fun W => (hpair _ _).mpr (hall W)

include M N hx hy in
/-- A common finite algebraic cover of the graph yields only finitely many
discrepancies on a curve meeting the graph infinitely often. -/
theorem finite_abel_discrepancies_of_graph_cover
    (m : pullback j j ⟶ J) (n : pullback h h ⟶ H)
    (hm : m ≫ j = pullback.fst j j ≫ j) (hn : n ≫ h = pullback.fst h h ≫ h)
    (ha : ∀ u v, (a (u + v)).val =
      pullback.lift (a u).val (a v).val ((a u).property.trans (a v).property.symm) ≫ m)
    (hb : ∀ u v, (b (u + v)).val =
      pullback.lift (b u).val (b v).val ((b u).property.trans (b v).property.symm) ≫ n)
    (e : Place K F ≃ Place K G) (φ : A →+ B) (hφ : ∀ P, y (e P) = φ (x P))
    (hcov : CoveredByCorrespondences e) (d : ℕ)
    (hs : ∀ z, ∃ t : Fin d → Place K F, ∑ i, x (t i) = z)
    (hfinite : ∃ z, {t : Fin d → Place K F | ∑ i, x (t i) = z}.Finite)
    (f : F →ₐ[K] L) (g : G →ₐ[K] L)
    (hf : f.toRingHom.IsIntegral) (hg : g.toRingHom.IsIntegral)
    (hfin : FiniteAlong K f) (hgin : FiniteAlong K g)
    (he : ∃ᶠ W : Place K L in cofinite, e (W.restrictAlong f hf) = W.restrictAlong g hg) :
    ∃ S : Set B, S.Finite ∧ ∀ W : Place K L,
      y (W.restrictAlong g hg) - y (e (W.restrictAlong f hf)) ∈ S := by
  obtain ⟨R, hr, hgraph, hpar⟩ :=
    exists_finite_correspondence_of_covered M N a b x y hx hy e hcov
  have him := hpar.correspondenceSum m n hm hn ha hb d
  let C (P : Place K F) (Q : Place K G) :=
    ∃ W : Place K L, W.restrictAlong f hf = P ∧ W.restrictAlong g hg = Q
  have hsat (z : A) (P : Place K F) (Q : Place K G) (hc : C P Q) :
      correspondenceSum x y R d (z + x P) (φ z + y Q) := by
    obtain ⟨W, rfl, rfl⟩ := hc
    refine relation_of_frequently_translated M N a b x y hx hy him z (φ z)
      f g hf hg hfin hgin (he.mono ?_) W
    intro V hv
    rw [← hv, hφ, ← map_add]
    exact correspondenceSum_graph φ e hφ hgraph hs _
  obtain ⟨z, hz⟩ := hfinite
  refine ⟨_, finite_discrepancies_of_translated_sums φ hr hz hsat, fun W => ?_⟩
  exact ⟨_, _, ⟨W, rfl, rfl⟩, by rw [hφ]⟩

end AnabelianGeometry.FiniteField

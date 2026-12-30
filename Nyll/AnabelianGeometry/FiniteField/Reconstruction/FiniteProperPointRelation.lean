/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.ProperPointAddition
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelSumRecursion

/-!
# Finite unions of proper images and sums of correspondences
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra

namespace AnabelianGeometry.FiniteField

universe u

variable {K : Type u} [Field K] {J H : Scheme.{u}} {j : J ⟶ Spec (.of K)}
  {h : H ⟶ Spec (.of K)} {A B : Type*}

/-- A relation presented by a finite collection of proper parametrizations. -/
def FiniteProperPointRelation (a : A ≃ SchemeHomOver (𝟙 (Spec (.of K))) j)
    (b : B ≃ SchemeHomOver (𝟙 (Spec (.of K))) h) (R : A → B → Prop) : Prop :=
  ∃ S : Set (A → B → Prop), S.Finite ∧ (∀ s ∈ S, ProperPointRelation a b s) ∧
    ∀ x y, R x y ↔ ∃ s ∈ S, s x y

variable {a : A ≃ SchemeHomOver (𝟙 (Spec (.of K))) j}
  {b : B ≃ SchemeHomOver (𝟙 (Spec (.of K))) h}

/-- A finite indexed family of parametrizations suffices. -/
theorem finiteProperPointRelation_of_finite_family {ι : Type*} [Finite ι]
    (S : ι → A → B → Prop) (hs : ∀ i, ProperPointRelation a b (S i))
    {R : A → B → Prop} (hr : ∀ x y, R x y ↔ ∃ i, S i x y) :
    FiniteProperPointRelation a b R := by
  refine ⟨Set.range S, Set.finite_range _, ?_, fun x y => ?_⟩
  · rintro _ ⟨i, rfl⟩
    exact hs i
  · rw [hr]
    exact ⟨fun ⟨i, hi⟩ => ⟨S i, ⟨i, rfl⟩, hi⟩, by
      rintro ⟨_, ⟨i, rfl⟩, hi⟩
      exact ⟨i, hi⟩⟩

/-- A finite union of proper images cuts out a closed condition on pairs. -/
theorem FiniteProperPointRelation.closed [IsAlgClosed K] [IsSeparated j] [IsSeparated h]
    {R : A → B → Prop} (hr : FiniteProperPointRelation a b R) :
    ∃ Z : Set ↥(pullback j h), IsClosed Z ∧ ∀ x y, R x y ↔
      (pullback.lift (a x).val (b y).val
        ((a x).property.trans (b y).property.symm)) (IsLocalRing.closedPoint K) ∈ Z := by
  obtain ⟨S, hs, hp, hr⟩ := hr
  have : Finite S := hs.to_subtype
  choose Z hZ he using fun s : S => (hp s s.property).closed
  refine ⟨⋃ s, Z s, isClosed_iUnion_of_finite hZ, fun x y => ?_⟩
  rw [hr, Set.mem_iUnion]
  exact ⟨fun ⟨s, hs, h⟩ => ⟨⟨s, hs⟩, (he ⟨s, hs⟩ x y).mp h⟩,
    fun ⟨s, h⟩ => ⟨s, s.property, (he s x y).mpr h⟩⟩

variable [AddCommGroup A] [AddCommGroup B]

/-- The n-fold sum, with multiplicities allowed, of a finite union of
properly parametrized relations is still such a union. -/
theorem FiniteProperPointRelation.correspondenceSum {X Y : Type*}
    {f : X → A} {g : Y → B} {R : X → Y → Prop}
    (hr : FiniteProperPointRelation a b
      (fun x y => ∃ p q, R p q ∧ f p = x ∧ g q = y))
    (m : pullback j j ⟶ J) (n : pullback h h ⟶ H)
    (hm : m ≫ j = pullback.fst j j ≫ j) (hn : n ≫ h = pullback.fst h h ≫ h)
    (ha : ∀ x y, (a (x + y)).val =
      pullback.lift (a x).val (a y).val ((a x).property.trans (a y).property.symm) ≫ m)
    (hb : ∀ x y, (b (x + y)).val =
      pullback.lift (b x).val (b y).val ((b x).property.trans (b y).property.symm) ≫ n)
    (d : ℕ) : FiniteProperPointRelation a b (correspondenceSum f g R d) := by
  induction d with
  | zero =>
    let r (x : A) (y : B) := x = 0 ∧ y = 0
    refine ⟨{r}, Set.finite_singleton _, ?_, fun x y => ?_⟩
    · intro s hs
      rw [Set.mem_singleton_iff.mp hs]
      exact properPointRelation_singleton a b 0 0
    · rw [correspondenceSum_zero]
      exact ⟨fun h => ⟨r, rfl, h⟩, by
        rintro ⟨s, hs, h⟩
        rw [Set.mem_singleton_iff.mp hs] at h
        exact h⟩
  | succ d ih =>
    obtain ⟨S, hs, hp, hr⟩ := hr
    obtain ⟨T, ht, hq, hd⟩ := ih
    refine ⟨Set.image2 pairRelationSum S T, Set.Finite.image2 _ hs ht, ?_, fun x y => ?_⟩
    · rintro _ ⟨s, hs, t, ht, rfl⟩
      exact (hp s hs).add (hq t ht) m n hm hn ha hb
    · rw [correspondenceSum_succ]
      constructor
      · rintro ⟨p, q, z, w, h, hu, hz, hw⟩
        obtain ⟨s, hs, hx⟩ := (hr _ _).mp ⟨p, q, h, rfl, rfl⟩
        obtain ⟨t, ht, hy⟩ := (hd _ _).mp hu
        exact ⟨_, ⟨s, hs, t, ht, rfl⟩, f p, g q, z, w, hx, hy, hz, hw⟩
      · rintro ⟨_, ⟨s, hs, t, ht, rfl⟩, u, v, z, w, hx, hy, hz, hw⟩
        obtain ⟨p, q, h, rfl, rfl⟩ := (hr u v).mpr ⟨s, hs, hx⟩
        exact ⟨p, q, z, w, h, (hd z w).mpr ⟨t, ht, hy⟩, hz, hw⟩

end AnabelianGeometry.FiniteField

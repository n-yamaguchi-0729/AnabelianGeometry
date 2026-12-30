/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelMissingSections

/-! # Recovering the missing places in the ordinary Jacobian -/

public section

universe u

namespace AlgebraicCurve.Modulus

open Divisor

variable {K F L : Type u} {α : Type*} [Field K] [IsAlgClosed K]
  [Field F] [Algebra K F] [IsCurveOver K F] [Algebra.EssFiniteType K F]
  [Field L] [Algebra K L] [IsCurveOver K L] [Algebra.EssFiniteType K L]
  [Infinite α] (x : α → Place K F) (y : α → Place K L)
  (hx : Function.Injective x) (hy : Function.Injective y)
  (hfin : Set.Finite (Set.range y)ᶜ)
  (hg : 0 < genusFF K F) (hg' : genusFF K F = genusFF K L)
  (m : Modulus K F) (n : Modulus K L)
  (p : Place K F) (hp : m p = 0) (q : Place K L) (hq : n q = 0)
  (hm : m = 0) (hn : n = 0) (φ : m.ClassGroupZero ≃+ n.ClassGroupZero)

local notation "a₁" => m.classAbel p hp (IsCurveOver.deg_eq_one_of_isAlgClosed p)
local notation "a₂" => n.classAbel q hq (IsCurveOver.deg_eq_one_of_isAlgClosed q)

variable (hφ : ∀ i : α,
  φ (m.classAbel p hp (IsCurveOver.deg_eq_one_of_isAlgClosed p) (x i)) =
    n.classAbel q hq (IsCurveOver.deg_eq_one_of_isAlgClosed q) (y i))

include hx hy hfin hg hg' hm hn hφ

/-- An omitted point cannot correspond to a class other than an omitted
point. The distinguishing tuple would yield an open effective divisor
where every effective representative must contain the omitted point. -/
theorem exists_missing_classAbel (P : Place K F) (hP : P ∉ Set.range x) :
    ∃ Q : Place K L, Q ∉ Set.range y ∧ φ (a₁ P) = a₂ Q := by
  obtain ⟨Q, hd, hQ⟩ := n.exists_degree_one_classAbel q hq (φ (a₁ P))
  by_contra hbad
  have hne (v : Place K L) (hv : v ∉ Set.range y) :
      ¬ IsPrincipal (Q - Finsupp.single v 1) := by
    intro hv'
    exact hbad ⟨v, hv, hQ.symm.trans ((n.degree_one_classAbel_eq_iff q hq hn Q hd v).mpr hv')⟩
  obtain ⟨t, ht, E, he, he'⟩ :=
    exists_distinguishing_open_tuple x y hx hy hfin hg hg' P Q hd hne
  let A : Divisor K F := Finsupp.single P 1 + ∑ j, Finsupp.single (x (t j)) 1
  let B : Divisor K L := Q + ∑ j, Finsupp.single (y (t j)) 1
  have hdeg : A.degree = B.degree := by
    unfold A B
    rw [map_add, map_add, hd, Divisor.degree_single, IsCurveOver.deg_eq_one_of_isAlgClosed,
      Nat.cast_one, mul_one, degree_sum_geometric_points (fun i => x (t i)),
      degree_sum_geometric_points (fun i => y (t i))]
  have hab : φ (evaluation a₁ A) = evaluation a₂ B := by
    simp only [A, B, map_add, map_sum, evaluation_single, one_zsmul, hφ, hQ]
  obtain ⟨D, hd', ho⟩ := exists_open_representative_of_classAbel x y m n p hp q hq
    hm hn φ hφ A B hdeg hab E he he'
  exact ht D hd' (ho P hP)

/-- Every place, whether open or missing, has its Abel image carried
to an actual place on the other complete curve. -/
theorem exists_place_classAbel (P : Place K F) :
    ∃ Q : Place K L, φ (a₁ P) = a₂ Q := by
  by_cases hP : P ∈ Set.range x
  · obtain ⟨i, rfl⟩ := hP
    exact ⟨y i, hφ i⟩
  · obtain ⟨Q, -, he⟩ := exists_missing_classAbel x y hx hy hfin hg hg'
      m n p hp q hq hm hn φ hφ P hP
    exact ⟨Q, he⟩

/-- The open Abel correspondence extends uniquely to all places. The
extended bijection respects principal divisors, dimensions of sections
and the complete linear systems with any imposed multiplicity conditions. -/
theorem existsUnique_classAbel_extension (hfin' : Set.Finite (Set.range x)ᶜ) :
    ∃! e : Place K F ≃ Place K L, (∀ i, e (x i) = y i) ∧
      (∀ v, φ (a₁ v) = a₂ (e v)) ∧
      (∀ D : Divisor K F, IsPrincipal (Finsupp.domCongr e D) ↔ D.IsPrincipal) ∧
      (∀ D : Divisor K F, ell (Finsupp.domCongr e D) = ell D) ∧
      ∀ D A : Divisor K F, Finsupp.domCongr e '' {B ∈ completeLinearSystem D | A ≤ B} =
        {B ∈ completeLinearSystem (Finsupp.domCongr e D) | Finsupp.domCongr e A ≤ B} := by
  have hgL : 0 < genusFF K L := hg' ▸ hg
  have hf := m.classAbel_injective_of_genus_pos p hp hm hg
  have hl := n.classAbel_injective_of_genus_pos q hq hn hgL
  have hr (i : α) : φ.symm (a₂ (y i)) = a₁ (x i) := by
    rw [← hφ, φ.symm_apply_apply]
  choose f h using exists_place_classAbel x y hx hy hfin hg hg'
    m n p hp q hq hm hn φ hφ
  have hf' : Function.Bijective f := by
    constructor
    · intro v w hvw
      apply hf
      apply φ.injective
      rw [h v, h w, hvw]
    · intro w
      obtain ⟨v, hv⟩ := exists_place_classAbel y x hy hx hfin' hgL hg'.symm
        n m q hq p hp hn hm φ.symm hr w
      refine ⟨v, hl ?_⟩
      rw [← h v, ← hv, φ.apply_symm_apply]
  let e := Equiv.ofBijective f hf'
  have he : ∀ v, φ (a₁ v) = a₂ (e v) := h
  have hpr := isPrincipal_domCongr_iff_of_classAbel e m n hm hn p hp q hq φ he
  refine ⟨e, ⟨fun i => hl ((he _).symm.trans (hφ i)), he, hpr, ell_domCongr e hpr p,
    image_completeLinearSystem_of_principal e hpr⟩, ?_⟩
  intro g hG
  exact Equiv.ext fun v => hl ((hG.2.1 v).symm.trans (he v))

end AlgebraicCurve.Modulus

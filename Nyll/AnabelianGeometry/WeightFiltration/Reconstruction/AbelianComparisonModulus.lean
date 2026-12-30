/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.ProC.Quotients.LeftQuotientProjectionSections
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.GroupTheory.OrderOfElement

/-! # One abelianization modulus for finitely many geometric isomorphisms -/

public section

open ProCGroups ProCGroups.ProC

namespace AnabelianGeometry.WeightFiltration

private theorem exists_power_modulus_omitting
    {A : Type*} [CommGroup A] [TopologicalSpace A] [IsTopologicalGroup A]
    [CompactSpace A] [T2Space A] [TotallyDisconnectedSpace A]
    (x : A) (hx : x ≠ 1) :
    ∃ n : ℕ, 0 < n ∧ x ∉ (powMonoidHom (α := A) n).range := by
  obtain ⟨H, hH⟩ := exists_openNormalSubgroup_not_mem hx
  let : Finite (A ⧸ (H : Subgroup A)) := H.quotientFinite
  let q := QuotientGroup.mk' (H : Subgroup A)
  let n := Nat.card (A ⧸ (H : Subgroup A))
  refine ⟨n, Nat.card_pos, ?_⟩
  rintro ⟨y, hy⟩
  have hq : q x = 1 := by
    rw [← hy]
    change q (y ^ n) = 1
    rw [map_pow, pow_card_eq_one']
  exact hH ((QuotientGroup.eq_one_iff x).mp hq)

/-- On a finite family of geometric abelian maps, agreement with one prescribed
map modulo a single positive integer forces exact agreement. The modulus can
be chosen divisible by any prescribed positive integer. -/
theorem exists_abelianComparisonModulus
    {S X A : Type*} [Finite S] [CommGroup A] [TopologicalSpace A] [IsTopologicalGroup A]
    [CompactSpace A] [T2Space A] [TotallyDisconnectedSpace A]
    (maps : S → X → A) (given : X → A) (m : ℕ) (hm : 0 < m) :
    ∃ n : ℕ, 0 < n ∧ m ∣ n ∧
      ∀ s, let q := QuotientGroup.mk' (powMonoidHom (α := A) n).range
        (∀ x, q (maps s x) = q (given x)) → maps s = given := by
  classical
  let : Fintype S := Fintype.ofFinite S
  have hex (s : S) :
      ∃ d : ℕ, 0 < d ∧
        ((∀ x, maps s x * (given x)⁻¹ ∈ (powMonoidHom (α := A) d).range) → maps s = given) := by
    by_cases h : maps s = given
    · exact ⟨1, Nat.one_pos, fun _ => h⟩
    · obtain ⟨x, hx⟩ := Function.ne_iff.mp h
      have hdiff : maps s x * (given x)⁻¹ ≠ 1 := fun he => hx (mul_inv_eq_one.mp he)
      obtain ⟨d, hd, hd'⟩ := exists_power_modulus_omitting _ hdiff
      exact ⟨d, hd, fun ha => (hd' (ha x)).elim⟩
  choose d hd hsep using hex
  let n := m * ∏ s : S, d s
  have hn : 0 < n := Nat.mul_pos hm (Finset.prod_pos fun s _ => hd s)
  refine ⟨n, hn, dvd_mul_right _ _, ?_⟩
  intro s q h
  have hdiv : d s ∣ n :=
    dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem d (Finset.mem_univ s)) _
  obtain ⟨r, hr⟩ := hdiv
  apply hsep s
  intro x
  have hq : q (maps s x * (given x)⁻¹) = 1 := by
    rw [map_mul, map_inv, h x, mul_inv_cancel]
  obtain ⟨y, hy⟩ : maps s x * (given x)⁻¹ ∈ (powMonoidHom (α := A) n).range :=
    (QuotientGroup.eq_one_iff _).mp hq
  refine ⟨y ^ r, ?_⟩
  change (y ^ r) ^ d s = maps s x * (given x)⁻¹
  change y ^ n = maps s x * (given x)⁻¹ at hy
  rw [← pow_mul, Nat.mul_comm, ← hr]
  exact hy

end AnabelianGeometry.WeightFiltration

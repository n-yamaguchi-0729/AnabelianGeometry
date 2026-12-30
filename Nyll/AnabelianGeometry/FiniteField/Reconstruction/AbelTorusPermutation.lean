/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelTorusAxes
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.GroupTheory.CosetCover
public import Mathlib.GroupTheory.OrderOfElement

/-! # Recognizing a permutation of the punctures by their coordinate subgroups -/

public section

namespace AlgebraicCurve.Modulus

open scoped Pointwise

variable {K I J A : Type*} [Field K] [IsAlgClosed K] [CommGroup A]
  [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  (q : (I → Kˣ) →* A) (p : (J → Kˣ) →* A)
  (hq : ∀ z, q z = 1 ↔ ∃ c : Kˣ, ∀ i, z i = c)
  (hp : ∀ z, p z = 1 ↔ ∃ c : Kˣ, ∀ i, z i = c)
  (hi : 3 ≤ Fintype.card I) (hj : 3 ≤ Fintype.card J)

omit [DecidableEq J] [Fintype J] in
private theorem exists_full_subgroup [Finite J] (H : J → Subgroup Kˣ)
    (h : ∀ x, ∃ j, x ∈ H j) : ∃ j, ∀ x, x ∈ H j := by
  let _ : Fintype J := Fintype.ofFinite J
  have hcov : ⋃ j ∈ Finset.univ, (1 : Kˣ) • (H j : Set Kˣ) = Set.univ := by
    apply Set.eq_univ_iff_forall.mpr
    intro x
    obtain ⟨j, hj⟩ := h x
    refine Set.mem_iUnion₂.mpr ⟨j, Finset.mem_univ j, ?_⟩
    rw [one_smul]
    exact hj
  obtain ⟨j, -, hj⟩ := Subgroup.exists_finiteIndex_of_leftCoset_cover
    (g := fun _ : J => (1 : Kˣ)) (H := H) hcov
  refine ⟨j, fun x => ?_⟩
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (x : K) (H j).index_pos
  have hn : z ≠ 0 := fun he => x.ne_zero
    (hz.symm.trans (by rw [he, zero_pow (H j).index_ne_zero]))
  have he : Units.mk0 z hn ^ (H j).index = x := Units.ext hz
  rw [← he]
  exact (H j).pow_index_mem _

include hq hi in
/-- Distinct coordinate subgroups in a torus of dimension at least two
cannot contain one another. -/
theorem torusAxis_le_iff {i j : I} :
    (torusAxis q i).range ≤ (torusAxis q j).range ↔ i = j := by
  refine ⟨fun h => ?_, fun he => he ▸ le_rfl⟩
  by_contra hij
  obtain ⟨k, -, hk⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s := ({i, j} : Finset I)) (t := Finset.univ)
    (Finset.card_le_two.trans_lt (show 2 < Fintype.card I from hi))
  rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
  obtain ⟨z, hz⟩ := (Set.finite_singleton (1 : K)).insert 0 |>.exists_notMem
  rw [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hz
  let a := Units.mk0 z hz.1
  obtain ⟨b, hb⟩ := h (show torusAxis q i a ∈ (torusAxis q i).range from ⟨a, rfl⟩)
  obtain ⟨c, hc⟩ := (torus_eq_iff q hq (Pi.mulSingle i a) (Pi.mulSingle j b)).mp hb.symm
  have h1 := hc k
  rw [Pi.mulSingle_eq_of_ne hk.1, Pi.mulSingle_eq_of_ne hk.2, mul_one] at h1
  have he := hc i
  rw [Pi.mulSingle_eq_same, Pi.mulSingle_eq_of_ne hij, mul_one, ← h1] at he
  exact hz.2 (congrArg Units.val he)

omit [Fintype I] [Fintype J] in
private theorem exists_axis_inclusion [Finite J]
    (h : ∀ i a, ∃ j, torusAxis q i a ∈ (torusAxis p j).range) (i : I) :
    ∃ j, (torusAxis q i).range ≤ (torusAxis p j).range := by
  obtain ⟨j, hj⟩ := exists_full_subgroup
    (fun j => (torusAxis p j).range.comap (torusAxis q i)) (h i)
  refine ⟨j, ?_⟩
  rintro _ ⟨a, rfl⟩
  exact hj a

include hq hp hi hj in
/-- A correspondence preserving the union of axes in both directions
induces a permutation. Divisibility rules out covering an axis by its
intersections with finitely many proper subgroups. -/
theorem exists_torus_permutation
    (h : ∀ i a, ∃ j, torusAxis q i a ∈ (torusAxis p j).range)
    (h' : ∀ j a, ∃ i, torusAxis p j a ∈ (torusAxis q i).range) :
    ∃ e : I ≃ J, ∀ i, (torusAxis q i).range = (torusAxis p (e i)).range := by
  choose f hf using exists_axis_inclusion q p h
  choose g hg using exists_axis_inclusion p q h'
  have hgf (i) : g (f i) = i :=
    ((torusAxis_le_iff q hq hi).mp ((hf i).trans (hg (f i)))).symm
  have hfg (j) : f (g j) = j :=
    ((torusAxis_le_iff p hp hj).mp ((hg j).trans (hf (g j)))).symm
  refine ⟨⟨f, g, hgf, hfg⟩, fun i => le_antisymm (hf i) ?_⟩
  have h := hg (f i)
  rw [hgf] at h
  exact h

end AlgebraicCurve.Modulus

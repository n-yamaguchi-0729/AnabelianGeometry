/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.Data.Fintype.Card

/-! # Dimension bounds from scalar actions on orbits -/

public section

universe u v

open Function Module

namespace LinearMap

variable {K : Type u} [Field K] {V : Type v} [AddCommGroup V] [Module K V]
    {ι : Type*} [Finite ι]

/-- A map whose image contains a linear hyperplane gives a lower
bound on the dimension of its source. A zero equation is allowed. -/
theorem card_le_finrank_add_one_of_hyperplane [Module.Finite K V]
    (f : V →ₗ[K] (ι → K)) (L : (ι → K) →ₗ[K] K) (h : L.ker ≤ f.range) :
    Nat.card ι ≤ finrank K V + 1 := by
  let := Fintype.ofFinite ι
  have hl := L.finrank_range_add_finrank_ker
  have hu := Submodule.finrank_le L.range
  have hk := (Submodule.finrank_mono h).trans f.finrank_range_le
  rw [Module.finrank_self] at hu
  rw [finrank_pi] at hl
  rw [Nat.card_eq_fintype_card, ← hl, add_comm]
  exact Nat.add_le_add hk hu

/-- Values of a scalar-equivariant family are determined by one
value per orbit. An orbit contributes no parameter if the scalar
is nontrivial on any of its stabilizers. -/
theorem finrank_add_card_le_of_orbit_stabilizers
    {P G : Type*} [SMul G P] (R : V →ₗ[K] (P → K)) (hR : Injective R)
    (p : P → ι) (hp : Surjective p)
    (ht : ∀ x y, p x = p y → ∃ g : G, g • x = y)
    (b : G → K) (hb : ∀ v g x, R v (g • x) = b g * R v x)
    (s : Set ι) (hs : ∀ i ∈ s, ∃ x g, p x = i ∧ g • x = x ∧ b g ≠ 1) :
    finrank K V + Nat.card s ≤ Nat.card ι := by
  classical
  let := Fintype.ofFinite ι
  let J := {i : ι // i ∉ s}
  let a (i : ι) := (hp i).choose
  have ha (i : ι) : p (a i) = i := (hp i).choose_spec
  let F : V →ₗ[K] (J → K) :=
    { toFun := fun v i ↦ R v (a i.val)
      map_add' := fun u v ↦ funext fun i ↦ congrFun (map_add R u v) (a i.val)
      map_smul' := fun c v ↦ funext fun i ↦ congrFun (map_smul R c v) (a i.val) }
  have hi : Injective F := by
    intro u v huv
    apply hR
    funext x
    obtain ⟨y, hy, he⟩ : ∃ y, p y = p x ∧ R u y = R v y := by
      by_cases h : p x ∈ s
      · obtain ⟨y, g, hy, hg, hn⟩ := hs (p x) h
        have hz (z : V) : R z y = 0 := by
          by_contra hne
          apply hn
          exact mul_right_cancel₀ hne ((hb z g y).symm.trans
            ((congrArg (R z) hg).trans (one_mul _).symm))
        exact ⟨y, hy, (hz u).trans (hz v).symm⟩
      exact ⟨a (p x), ha _, congrFun huv ⟨p x, h⟩⟩
    obtain ⟨g, rfl⟩ := ht y x hy
    rw [hb, hb, he]
  have hl := LinearMap.finrank_le_finrank_of_injective hi
  rw [finrank_pi] at hl
  have hu : Fintype.card s ≤ Fintype.card ι :=
    Fintype.card_le_of_injective _ (Subtype.val_injective (p := fun i ↦ i ∈ s))
  unfold J at hl
  rw [Fintype.card_subtype_compl] at hl
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  exact (Nat.le_sub_iff_add_le hu).mp hl

end LinearMap

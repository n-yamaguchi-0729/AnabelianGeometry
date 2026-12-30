/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import Mathlib.Topology.Instances.ZMod
public import Mathlib.Topology.Constructions
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.Data.ZMod.Basic

/-!
# A rank-three elementary abelian quotient

Such a quotient cannot be accounted for by the residue and tame characters.
The kernel of their successive restrictions must have nontrivial image.
-/

@[expose] public section

namespace Nyll.NeukirchUchida.LocalShape

/-- A profinite group admitting an elementary abelian quotient of rank three. -/
def Large (p : ℕ) (J : Type*) [Group J] [TopologicalSpace J] : Prop :=
  ∃ f : J →ₜ* (Fin 3 → Multiplicative (ZMod p)), Function.Surjective f

variable {G C T : Type*} [Group G] [Group C] [Group T] [IsCyclic C] [IsCyclic T]
    {p : ℕ} [Fact p.Prime]

private theorem cyclic_factor (q : G →* C) :
    ∃ g : G, ∀ x : G, ∃ i : ℤ, ∃ y : q.ker, x = g ^ i * y.val := by
  obtain ⟨⟨_, g, rfl⟩, hg⟩ := IsCyclic.exists_generator (α := q.range)
  refine ⟨g, fun x ↦ ?_⟩
  obtain ⟨i, hi⟩ := hg ⟨q x, x, rfl⟩
  have h : q g ^ i = q x := congrArg Subtype.val hi
  exact ⟨i, ⟨(g ^ i)⁻¹ * x, by rw [MonoidHom.mem_ker, map_mul, map_inv, map_zpow, h,
    inv_mul_cancel]⟩, (mul_inv_cancel_left _ _).symm⟩

private theorem cyclic_card (x : Fin 3 → Multiplicative (ZMod p)) :
    Nat.card (Subgroup.zpowers x) ≤ p := by
  rw [Nat.card_zpowers]
  have hp : p.Prime := Fact.out
  apply orderOf_le_of_pow_eq_one hp.pos
  ext i
  change p • (x i).toAdd = 0
  rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]

/-- Any two consecutive cyclic quotients leave a nonzero image in a
rank-three elementary abelian quotient. -/
theorem exists_ne_one_of_cyclic (f : G →* (Fin 3 → Multiplicative (ZMod p)))
    (hf : Function.Surjective f) (q : G →* C) (t : q.ker →* T) :
    ∃ x : q.ker, t x = 1 ∧ f x.val ≠ 1 := by
  classical
  by_contra! h
  obtain ⟨g, hg⟩ := cyclic_factor q
  obtain ⟨v, hv⟩ := cyclic_factor t
  let π : Subgroup.zpowers (f g) × Subgroup.zpowers (f v.val) →
      (Fin 3 → Multiplicative (ZMod p)) := fun z ↦ z.1.val * z.2.val
  have hs : Function.Surjective π := by
    intro y
    obtain ⟨x, rfl⟩ := hf y
    obtain ⟨i, w, rfl⟩ := hg x
    obtain ⟨j, z, rfl⟩ := hv w
    refine ⟨(⟨_, i, rfl⟩, ⟨_, j, rfl⟩), ?_⟩
    simp only [π, Subgroup.coe_mul, Subgroup.coe_zpow, map_mul, map_zpow,
      h z.val z.property, mul_one]
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have : Finite (Multiplicative (ZMod p)) := Finite.of_equiv _ Multiplicative.ofAdd
  have hc := Nat.card_le_card_of_surjective π hs
  rw [Nat.card_prod] at hc
  have hcard : Nat.card (Fin 3 → Multiplicative (ZMod p)) = p ^ 3 := by
    rw [Nat.card_fun, Nat.card_fin, Nat.card_congr Multiplicative.toAdd,
      Nat.card_eq_fintype_card, ZMod.card]
  rw [hcard] at hc
  have hp : p.Prime := Fact.out
  exact (Nat.pow_lt_pow_right hp.one_lt (show 2 < 3 by decide)).not_ge
    (hc.trans (by rw [pow_two]; exact Nat.mul_le_mul (cyclic_card _) (cyclic_card _)))

end Nyll.NeukirchUchida.LocalShape

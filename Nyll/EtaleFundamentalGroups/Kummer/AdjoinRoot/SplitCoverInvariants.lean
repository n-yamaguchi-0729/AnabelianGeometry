/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.Algebra.Pi
public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.Algebra.Group.Action.Pretransitive
public import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup

/-! # Invariants of a transitively permuted split cover -/

@[expose] public section

noncomputable section

namespace EtaleFundamentalGroups.Kummer

universe u v w

variable {R T : Type u} [CommRing R] [CommRing T] [Algebra R T]
  {G : Type v} [Group G] {I : Type w} [MulAction G I]

/-- In the split algebra, an invariant tuple is equivariant for the
permutation on the factors and the common action on their coefficients. -/
def equivariantFunctionsSubalgebra (ρ : G →* (T ≃ₐ[R] T)) : Subalgebra R (I → T) where
  carrier := {x | ∀ g : G, ∀ i : I, x (g • i) = ρ g (x i)}
  zero_mem' := fun g _ ↦ (map_zero (ρ g)).symm
  one_mem' := fun g _ ↦ (map_one (ρ g)).symm
  add_mem' hx hy g i := by simp only [Pi.add_apply, hx g i, hy g i, map_add]
  mul_mem' hx hy g i := by simp only [Pi.mul_apply, hx g i, hy g i, map_mul]
  algebraMap_mem' r := fun g _ ↦ ((ρ g).commutes r).symm

/-- The coefficients fixed by every element stabilizing the chosen factor. -/
def stabilizerFixedSubalgebra (ρ : G →* (T ≃ₐ[R] T)) (i : I) : Subalgebra R T where
  carrier := {x | ∀ g : G, g • i = i → ρ g x = x}
  zero_mem' := fun g _ ↦ map_zero (ρ g)
  one_mem' := fun g _ ↦ map_one (ρ g)
  add_mem' hx hy g hg := by rw [map_add, hx g hg, hy g hg]
  mul_mem' hx hy g hg := by rw [map_mul, hx g hg, hy g hg]
  algebraMap_mem' r := fun g _ ↦ (ρ g).commutes r

/-- On an orbit of split factors, the invariant algebra is isomorphic to
the stabilizer-fixed algebra on any chosen factor. The forward map is
evaluation on that actual factor. -/
def equivariantFunctionsEvalAlgEquiv [MulAction.IsPretransitive G I]
    (ρ : G →* (T ≃ₐ[R] T)) (i : I) :
    equivariantFunctionsSubalgebra (I := I) ρ ≃ₐ[R] stabilizerFixedSubalgebra ρ i := by
  let evaluate := (Pi.evalAlgHom R (fun _ : I ↦ T) i).comp
    (equivariantFunctionsSubalgebra (I := I) ρ).val
  let f := evaluate.codRestrict (stabilizerFixedSubalgebra ρ i) (fun x g hg ↦ by
    have hx := x.property g i
    rw [hg] at hx
    exact hx.symm)
  refine AlgEquiv.ofBijective f ⟨?_, ?_⟩
  · intro x y hxy
    have hi : x.val i = y.val i := congrArg Subtype.val hxy
    apply Subtype.ext
    funext j
    obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq G i j
    rw [x.property g i, y.property g i, hi]
  · intro x
    have transport (j : I) : ∃ g : G, g • i = j := MulAction.exists_smul_eq G i j
    let g (j : I) := Classical.choose (transport j)
    have hg (j : I) : g j • i = j := Classical.choose_spec (transport j)
    have hmul (a b : G) (z : T) : ρ (a * b) z = ρ a (ρ b z) := by
      rw [map_mul]
      rfl
    have hagree (a b : G) (hab : a • i = b • i) : ρ a x.val = ρ b x.val := by
      have hfix : (b⁻¹ * a) • i = i := by rw [mul_smul, hab, inv_smul_smul]
      calc
        ρ a x.val = ρ (b * (b⁻¹ * a)) x.val := by rw [← mul_assoc, mul_inv_cancel, one_mul]
        _ = ρ b (ρ (b⁻¹ * a) x.val) := hmul _ _ _
        _ = ρ b x.val := congrArg (ρ b) (x.property _ hfix)
    let y : equivariantFunctionsSubalgebra (I := I) ρ := ⟨fun j ↦ ρ (g j) x.val, by
      intro a j
      calc
        ρ (g (a • j)) x.val = ρ (a * g j) x.val :=
          hagree _ _ (by rw [hg, mul_smul, hg])
        _ = ρ a (ρ (g j) x.val) := hmul _ _ _⟩
    refine ⟨y, Subtype.ext ?_⟩
    change ρ (g i) x.val = x.val
    exact x.property _ (hg i)

@[simp] theorem equivariantFunctionsEvalAlgEquiv_apply [MulAction.IsPretransitive G I]
    (ρ : G →* (T ≃ₐ[R] T)) (i : I) (x : equivariantFunctionsSubalgebra (I := I) ρ) :
    (equivariantFunctionsEvalAlgEquiv ρ i x).val = x.val i := rfl

/-- A generator of the stabilizer suffices to test whether a coefficient
is fixed by the stabilizer. -/
theorem stabilizerFixedSubalgebra_eq_equalizer_of_generator
    (ρ : G →* (T ≃ₐ[R] T)) (i : I) (g₀ : G) (hg₀ : g₀ • i = i)
    (hgen : ∀ g : G, g • i = i → g ∈ Subgroup.zpowers g₀) :
    stabilizerFixedSubalgebra ρ i = AlgHom.equalizer (ρ g₀).toAlgHom (AlgHom.id R T) := by
  ext x
  rw [AlgHom.mem_equalizer]
  change (∀ g : G, g • i = i → ρ g x = x) ↔ ρ g₀ x = x
  refine ⟨fun hx ↦ hx g₀ hg₀, fun hx g hg ↦ ?_⟩
  let H : Subgroup G :=
    { carrier := {h | ρ h x = x}
      one_mem' := by
        change ρ 1 x = x
        rw [map_one]
        rfl
      mul_mem' := fun {a b} ha hb ↦ by
        change ρ (a * b) x = x
        rw [map_mul]
        change ρ a (ρ b x) = x
        rw [show ρ b x = x from hb]
        exact ha
      inv_mem' := fun {a} ha ↦ by
        change ρ a⁻¹ x = x
        rw [map_inv]
        change (ρ a).symm x = x
        exact (ρ a).symm_apply_eq.mpr (show ρ a x = x from ha).symm }
  exact (Subgroup.zpowers_le.mpr (show g₀ ∈ H from hx)) (hgen g hg)

end EtaleFundamentalGroups.Kummer

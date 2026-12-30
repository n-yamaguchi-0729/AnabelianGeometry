/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.Kummer.AdjoinRoot.SplitCoverFactorPermutation

/-! # The action on factors of a split semilinear cover -/

public section

noncomputable section

namespace EtaleFundamentalGroups.Kummer

universe u v w

/-- A semilinear group action on the algebra of a split cover induces an
action on its actual factors, and evaluation on a moved factor commutes
with the indicated action on its coefficient. -/
theorem exists_mulAction_of_split_semilinear
    {D : Type u} [CommRing D] [IsDomain D] {I : Type v} [Finite I]
    {G : Type w} [Group G] (τ : G →* (D ≃+* D)) (γ : G →* ((I → D) ≃+* (I → D)))
    (hγ : ∀ g b i, γ g (algebraMap D (I → D) b) i = τ g b) :
    ∃ A : MulAction G I, ∀ (g : G) (x : I → D) (i : I),
      γ g x (@SMul.smul G I A.toSMul g i) = τ g (x i) := by
  classical
  have choose_index (g : G) : ∃! k : I → I, ∀ x i, γ g x i = τ g (x (k i)) :=
    existsUnique_semilinear_pi_index (τ g) (γ g).toRingHom (hγ g)
  let p (g : G) := Classical.choose (choose_index g)
  have hp (g : G) (x : I → D) (i : I) : γ g x i = τ g (x (p g i)) :=
    (Classical.choose_spec (choose_index g)).1 x i
  have hOne : p 1 = id := by
    symm
    apply (Classical.choose_spec (choose_index (1 : G))).2
    intro x i
    rw [map_one, map_one]
    rfl
  have hMul (g h : G) : p (g * h) = p h ∘ p g := by
    symm
    apply (Classical.choose_spec (choose_index (g * h))).2
    intro x i
    calc
      γ (g * h) x i = γ g (γ h x) i := by rw [map_mul]; rfl
      _ = τ g (τ h (x ((p h ∘ p g) i))) := by rw [hp g, hp h]; rfl
      _ = τ (g * h) (x ((p h ∘ p g) i)) := by rw [map_mul]; rfl
  let A : MulAction G I :=
    { smul := fun g i ↦ p g⁻¹ i
      one_smul := fun i ↦ by
        change p (1 : G)⁻¹ i = i
        rw [inv_one, hOne]
        rfl
      mul_smul := fun g h i ↦ by
        change p (g * h)⁻¹ i = p g⁻¹ (p h⁻¹ i)
        rw [mul_inv_rev, hMul]
        rfl }
  refine ⟨A, ?_⟩
  intro g x i
  change γ g x (p g⁻¹ i) = τ g (x i)
  rw [hp]
  have hi : p g (p g⁻¹ i) = i := by
    have h := (hMul g⁻¹ g).symm
    rw [inv_mul_cancel, hOne] at h
    exact congrFun h i
  rw [hi]

end EtaleFundamentalGroups.Kummer

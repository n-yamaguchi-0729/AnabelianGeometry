/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.GaloisCovers.NativeThreeStepCoverRepointing

/-! # The original normal covering subgroup at a chosen fibre path -/

public section

noncomputable section

open CategoryTheory CategoryTheory.PreGaloisCategory
open ProCGroups.Abelian

namespace AlgebraicGeometry.FiniteEtale

universe u

/-- For a normal covering subgroup the literal inclusion has the same image
under every chosen path from the new cover point to the old base point. -/
theorem exists_normalCoverGroupEquiv_of_fiberIso
    {S : Scheme.{u}} [ConnectedSpace S]
    {Ω Λ : Type u} [Field Ω] [Field Λ] [IsSepClosed Ω] [IsSepClosed Λ]
    (xi : Spec (.of Ω) ⟶ S) (A : FiniteEtale S) [IsConnected A]
    (y : (fiber xi).obj A) (N : Subgroup π₁ᵉᵗ(xi)) [N.Normal]
    (hy : MulAction.stabilizer π₁ᵉᵗ(xi) y = N)
    (x : Spec (.of Λ) ⟶ A.left) (s : fiber (x ≫ A.hom) ≅ fiber xi) :
    ∃ e : π₁ᵉᵗ(x) ≃ₜ* N, ∀ g, (e g : π₁ᵉᵗ(xi)) =
      continuousConjAut s (fundamentalGroupHom A.hom x g) := by
  obtain ⟨t, i, hi⟩ := exists_cover_repointing_subgroup_equiv xi A y N hy x
  let z : π₁ᵉᵗ(xi) := Aut.of (t.symm ≪≫ s)
  let b := continuousConjAut s
  have hz (g : π₁ᵉᵗ(x ≫ A.hom)) : b g = MulAut.conj z (continuousConjAut t g) :=
    continuousConjAut_eq_conj t s g
  have hN (g : π₁ᵉᵗ(xi)) : MulAut.conj z g ∈ N ↔ g ∈ N := by
    constructor
    · intro h
      have h' := Subgroup.Normal.conj_mem' ‹N.Normal› _ h z
      simpa only [MulAut.conj_apply, mul_assoc, inv_mul_cancel_left, inv_mul_cancel, mul_one]
        using h'
    · intro h
      exact (inferInstance : N.Normal).conj_mem g h z
  let W := N.comap (continuousConjAut t).toMulEquiv.toMonoidHom
  let j : W ≃ₜ* N := subgroupEquivOfMem b W N (fun g => by
    change continuousConjAut t g ∈ N ↔ b g ∈ N
    rw [hz]
    exact (hN _).symm)
  refine ⟨i.trans j, fun g => ?_⟩
  change b (i g).val = _
  rw [hi]

end AlgebraicGeometry.FiniteEtale

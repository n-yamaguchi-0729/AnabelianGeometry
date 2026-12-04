module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.EtaleFundamentalGroups.Inertia.Tame.TameMixedInertiaArithmeticIndices
public import Nyll.AnabelianGeometry.WeightFiltration.MarkedModels.TwoPrimeSetTopCover

/-! # The original top cover is tame -/

public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.FiniteEtale CategoryTheory
open CategoryTheory.PreGaloisCategory ProCGroups.Abelian.MixedAbelianProSigma

namespace EtaleFundamentalGroups.Tame

universe u

/-- The actual pointed top cover of the mixed quotient has arithmetic
stabilizer containing the kernel of the original tame projection. -/
theorem tameProjection_ker_le_stabilizer_of_pointedTopCover
    (k κ : Type u) [Field k] [Field κ] [Algebra k κ] [IsAlgClosure k κ] [IsSepClosure k κ]
    {C X : Scheme.{u}} [IsIntegral C] [IsIntegral X]
    (c : C ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 c]
    (j : X ⟶ C) [IsOpenImmersion j]
    {Ω : Type u} [Field Ω] [IsSepClosed Ω] (xi : Spec (.of Ω) ⟶ X)
    (sigma sigma' : Set ℕ)
    (U : OpenNormalSubgroup (TwoPrimeSet.ArithmeticAbelianQuotient sigma sigma'
      (tameArithmeticProjection k κ c j xi)))
    (W : FiniteEtale X) (y : Spec (.of Ω) ⟶ W.left) (hy : y ≫ W.hom = xi) :
    let π := tameArithmeticProjection k κ c j xi
    let t := tameProjection c j xi
    let N := TwoPrimeSet.abelianFirstTopEtaleArithmetic sigma sigma' π U t
    ∀ e : π₁ᵉᵗ(y) ≃ₜ* (N : Subgroup π₁ᵉᵗ(xi)),
      (∀ g, (e g).val = pointedFundamentalGroupHom W.hom y xi hy g) →
      t.toMonoidHom.ker ≤ MulAction.stabilizer π₁ᵉᵗ(xi)
        ((fiberObjEquivHom xi W).symm (Over.homMk y hy)) := by
  intro π t N e he g hg
  rw [← pointedFundamentalGroupHom_range_eq_stabilizer W y xi hy]
  have hg' : g ∈ N := by
    change t g ∈ TwoPrimeSet.abelianFirstTopCoverOriginal sigma sigma' π U
    rw [show t g = 1 from hg]
    exact Subgroup.one_mem _
  let a : N := ⟨g, hg'⟩
  exact ⟨e.symm a, (he (e.symm a)).symm.trans (congrArg Subtype.val (e.apply_symm_apply a))⟩

end EtaleFundamentalGroups.Tame

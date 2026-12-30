module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AnabelianGeometry.WeightFiltration.BoundaryInertia.TameMixedInertiaCoverChart
public import Nyll.EtaleFundamentalGroups.GaloisCovers.PullbackComponent
public import Nyll.EtaleFundamentalGroups.GeometricFiber.PointedCoverImage

/-! # The actual geometric deck action for a specified arithmetic cover -/

public section

noncomputable section

open CategoryTheory CategoryTheory.PreGaloisCategory EtaleFundamentalGroups

namespace AlgebraicGeometry.FiniteEtale

universe u v

/-- If a specified finite quotient has the fundamental group of the original
connected cover as its kernel, its deck labels are the actual field labels. -/
theorem exists_galoisCover_functionFieldDeck_of_identified_kernel
    {X : Scheme.{u}} [IsIntegral X] [ConnectedSpace X] [IsNormalIntegral X]
    [IsLocallyNoetherian X]
    {Ω : Type u} [Field Ω] [IsSepClosed Ω] (x : Spec (.of Ω) ⟶ X)
    (W : FiniteEtale X) [IsConnected W] (y : Spec (.of Ω) ⟶ W.left) (hy : y ≫ W.hom = x)
    {D : Type v} [Group D] (q : π₁ᵉᵗ(x) →* D) (hq : Function.Surjective q)
    (hk : q.ker = (pointedFundamentalGroupHom W.hom y x hy).toMonoidHom.range) :
    ∃ hW : IsGalois W,
      let : IsGalois W := hW
      let : IsIntegral W.left := isIntegral_left_of_isConnected_finiteEtale W
      let : Algebra X.functionField W.left.functionField := finiteEtaleFunctionFieldAlgebra W
      let w := (fiberObjEquivHom x W).symm (Over.homMk y hy)
      ∃ e : D ≃* Gal(W.left.functionField/X.functionField),
        ∀ g, e (q g) = EtaleFundamentalGroups.finiteEtaleGaloisCoverFunctionFieldQuotientMonoidHom
          x W hW w g := by
  let w := (fiberObjEquivHom x W).symm (Over.homMk y hy)
  have hw : q.ker = MulAction.stabilizer (π₁ᵉᵗ(x)) w :=
    hk.trans (pointedFundamentalGroupHom_range_eq_stabilizer W y x hy)
  have hn : (MulAction.stabilizer (π₁ᵉᵗ(x)) w).Normal := hw ▸ (inferInstance : q.ker.Normal)
  let hW := isGalois_of_stabilizer_normal (fiber x) W w hn
  refine ⟨hW, ?_⟩
  have hh := EtaleFundamentalGroups.finiteEtaleGaloisCoverFunctionFieldQuotientMonoidHom_ker
    x W hW w
  exact exists_finiteEtaleGaloisCoverFunctionFieldDeckEquiv x W hW w q hq (hw.trans hh.symm)

end AlgebraicGeometry.FiniteEtale

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Geometry.Schemes.Cohomology.TwoAffineCoverHomOverIsFrameOnPullback

/-! # Transport of transition functions along an algebra map -/

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits NeronModelInfra

namespace AlgebraicGeometry.Scheme.TwoAffineOpenCover

theorem exists_isFrameOn_pullback_stage_of_map_eq_smul
    {R : Type u} [CommRing R] {C : Scheme.{u}} (𝒱 : C.TwoAffineOpenCover) (c : C ⟶ Spec (.of R))
    {A₀ A' : Type u} [CommRing A₀] [CommRing A'] [Algebra R A₀] [Algebra R A'] (φ : A₀ →ₐ[R] A')
    (M : (Limits.pullback c (specMap R A₀)).Modules)
    (s₀ : Γ(M, (𝒱.pullback c A₀).U0)) (s₁ : Γ(M, (𝒱.pullback c A₀).U1))
    (hs₀ : Scheme.Modules.IsFrameOn s₀ (𝒱.pullback c A₀).U0)
    (hs₁ : Scheme.Modules.IsFrameOn s₁ (𝒱.pullback c A₀).U1)
    (t : Γ(Limits.pullback c (specMap R A₀), (𝒱.pullback c A₀).U0 ⊓ (𝒱.pullback c A₀).U1))
    (ht : M.presheaf.map (homOfLE inf_le_right).op s₁ = t • M.presheaf.map (homOfLE inf_le_left).op
      s₀) :
    ∃ (s₀' : Γ((Scheme.Modules.pullback (HomOver.stage 𝒱 c φ).hom).obj M, (𝒱.pullback c A').U0))
      (s₁' : Γ((Scheme.Modules.pullback (HomOver.stage 𝒱 c φ).hom).obj M, (𝒱.pullback c A').U1)),
      Scheme.Modules.IsFrameOn s₀' (𝒱.pullback c A').U0 ∧ Scheme.Modules.IsFrameOn s₁' (𝒱.pullback
        c A').U1 ∧
      ((Scheme.Modules.pullback (HomOver.stage 𝒱 c φ).hom).obj M).presheaf.map (homOfLE
        inf_le_right).op s₁' =
        (show Γ(Limits.pullback c (specMap R A'), (𝒱.pullback c A').U0 ⊓ (𝒱.pullback c A').U1) from
          (HomOver.stage 𝒱 c φ).map01 t) •
        ((Scheme.Modules.pullback (HomOver.stage 𝒱 c φ).hom).obj M).presheaf.map (homOfLE
          inf_le_left).op s₀' :=
  (HomOver.stage 𝒱 c φ).exists_isFrameOn_pullback_of_map_eq_smul M s₀ s₁ hs₀ hs₁ t ht

end AlgebraicGeometry.Scheme.TwoAffineOpenCover

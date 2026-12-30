/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JacobianVarieties.Picard.Deformation.IsFrameOnMapEqOneAddEpsMulSmul
public import Nyll.JacobianVarieties.Picard.Deformation.PicDualNumberDeformationClassSpec

/-!
# Frames of a rigidified dual-number deformation

The trivial reduction permits application of the general theorem on local frames.
-/

@[expose] public section

namespace AlgebraicGeometry.RelPicard.RigKerDualNumber

universe u

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry NeronModelInfra
open CategoryTheory.MonoidalCategory AlgebraicGeometry.Scheme.TwoAffineOpenCover

/-- A rigidified deformation has two local frames with a normalized infinitesimal transition. -/
theorem exists_isFrameOn_and_map_eq_oneAddEpsMul_smul
    {R : Type u} [CommRing R] {C : Scheme.{u}} (c : C ⟶ Spec (.of R)) (ε : SchemeHomOver (𝟙 (Spec
      (.of R))) c)
    (A : Type u) [CommRing A] [Algebra R A] (𝒱 : C.TwoAffineOpenCover) (M :
      RigKerDualNumber.Carrier c ε A) :
    ∃ (e₀ : Γ(M.val.L, (𝒱.pullback c (DualNumber A)).U0)) (e₁ : Γ(M.val.L, (𝒱.pullback c (DualNumber
      A)).U1))
      (f : ((𝒱.pullback c A).cover (pullback.snd c (specMap R A))).A01),
      Scheme.Modules.IsFrameOn e₀ (𝒱.pullback c (DualNumber A)).U0 ∧
      Scheme.Modules.IsFrameOn e₁ (𝒱.pullback c (DualNumber A)).U1 ∧
      M.val.L.presheaf.map (homOfLE inf_le_right).op e₁ =
        (show Γ(Limits.pullback c (specMap R (DualNumber A)),
                (𝒱.pullback c (DualNumber A)).U0 ⊓ (𝒱.pullback c (DualNumber A)).U1)
            from oneAddEpsMul A 𝒱 c f) • M.val.L.presheaf.map (homOfLE inf_le_left).op e₀ :=
  RelPicard.exists_isFrameOn_and_map_eq_oneAddEpsMul_smul_of_nonempty_pullback_iso_unit
    c A 𝒱 M.val.L M.val.isInvertible M.property

end AlgebraicGeometry.RelPicard.RigKerDualNumber

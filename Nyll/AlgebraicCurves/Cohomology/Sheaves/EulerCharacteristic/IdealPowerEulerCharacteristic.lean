/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Cohomology.Sheaves.EulerCharacteristic.InverseIdealPowerEulerCharacteristic

/-! # The opposite degree of the ideal sheaf -/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

universe u v

namespace AlgebraicGeometry


namespace Scheme.IdealSheafData.IsInvertible

theorem eulerChar_sectionsOf_pullback_pow_module_tensor_eq_sub_mul
    {k : Type u} [Field k] {X Y : Scheme.{u}} (ι : Y ⟶ X) (y : Y ⟶ Spec (CommRingCat.of k))
      [IsProper y]
    {I : X.IdealSheafData} (hI : I.IsInvertible) (hIY : (I.comap ι).IsInvertible) {d : ℕ}
    (hZ : IsFinite ((I.comap ι).subschemeι ≫ y))
    (hdeg : ∀ t : Spec (CommRingCat.of k), ((I.comap ι).subschemeι ≫ y).finrank t = d)
    (M : X.Modules) (hM : Scheme.Modules.IsInvertible M) (r : ℕ) (𝒲 : Y.TwoAffineOpenCover) :
    (Module.finrank k (𝒲.sectionsOf y ((Scheme.Modules.pullback ι).obj ((I ^ r).module ⊗ M))).H0 :
      ℤ)
        - Module.finrank k (𝒲.sectionsOf y ((Scheme.Modules.pullback ι).obj ((I ^ r).module ⊗
          M))).H1
      = (Module.finrank k (𝒲.sectionsOf y ((Scheme.Modules.pullback ι).obj M)).H0 : ℤ)
        - Module.finrank k (𝒲.sectionsOf y ((Scheme.Modules.pullback ι).obj M)).H1 - r * d := by
  exact ((hI.hasEulerDegree ι y 𝒲 hIY hZ hdeg).pow r).untwist hM

end Scheme.IdealSheafData.IsInvertible

end AlgebraicGeometry

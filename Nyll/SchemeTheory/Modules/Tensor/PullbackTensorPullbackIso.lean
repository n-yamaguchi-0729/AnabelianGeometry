/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.Modules.LocallyFreeOfRank
public import Nyll.SchemeTheory.Modules.Invertible.Invertible
public import Nyll.SchemeTheory.Modules.Tensor.Monoidal
public import Nyll.SchemeTheory.Modules.Tensor.PullbackMonoidal

/-! # Tensoring by a line bundle trivialized on a base open -/

@[expose] public section

universe u

open CategoryTheory MonoidalCategory

namespace AlgebraicGeometry.Scheme.Modules

/-- A unit model pulls back on the same opens as its one-element basis. -/
theorem HasUnitModel.pullback {Y T : Scheme.{u}} (q : Y ⟶ T)
    {N : T.Modules} {V : T.Opens} (h : HasUnitModel N V) :
    HasUnitModel ((Modules.pullback q).obj N) (q ⁻¹ᵁ V) :=
  (hasFreeModel_one_iff _ _).mp (HasFreeModel.pullback q ((hasFreeModel_one_iff N V).mpr h))

theorem nonempty_pullback_tensor_pullback_iso_of_trivial_on_open
    {Y T : Scheme.{u}} (q : Y ⟶ T) (V : T.Opens) (L : Y.Modules) (N : T.Modules)
    (eN : (pullback V.ι).obj N ≅ 𝟙_ V.toScheme.Modules) :
    Nonempty ((pullback (q ⁻¹ᵁ V).ι).obj (L ⊗ (pullback q).obj N) ≅
      (pullback (q ⁻¹ᵁ V).ι).obj L) := by
  have model := HasUnitModel.pullback q (N := N) (V := V) ⟨eN⟩
  obtain ⟨e⟩ := model
  exact ⟨pullbackTensorObjIso (q ⁻¹ᵁ V).ι L _ ≪≫ whiskerLeftIso _ e ≪≫ ρ_ _⟩

end AlgebraicGeometry.Scheme.Modules

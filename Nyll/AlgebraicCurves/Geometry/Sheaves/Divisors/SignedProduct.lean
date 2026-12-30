/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.InvertibleIdealModuleTensorInvModuleIso
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.InvertibleIdealMulInvModuleIsoTensor
public import Nyll.AlgebraicCurves.Geometry.Schemes.RigidifiedLineBundleOfInvertible

/-! # Products of signed invertible ideals -/

@[expose] public section

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.IdealSheafData

variable {Y : Scheme.{u}}

private theorem splitFactors {I J K L : Y.IdealSheafData}
    (i : I.IsInvertible) (j : J.IsInvertible) (k : K.IsInvertible) (l : L.IsInvertible) :
    Nonempty ((I * K).invModule ⊗ (J * L).module ≅
      (I.invModule ⊗ J.module) ⊗ (K.invModule ⊗ L.module)) := by
  obtain ⟨left⟩ := i.nonempty_mul_invModule_iso_tensor k
  obtain ⟨right⟩ := j.nonempty_mul_module_iso_tensor l
  exact ⟨(left ⊗ᵢ right) ≪≫ Modules.tensorTensorTensorComm _ _ _ _⟩

/-- Multiplying numerator and denominator by the same ideal does not change the twist. -/
private theorem extendPair {I J K : Y.IdealSheafData}
    (i : I.IsInvertible) (j : J.IsInvertible) (k : K.IsInvertible) :
    Nonempty ((I * K).invModule ⊗ (J * K).module ≅ I.invModule ⊗ J.module) := by
  obtain ⟨e⟩ := splitFactors i j k k
  obtain ⟨cancel⟩ := k.nonempty_module_tensor_invModule_iso.2
  exact ⟨e ≪≫ whiskerLeftIso _ cancel ≪≫ ρ_ _⟩

theorem signedProductIso {ι : Type*} (I J : ι → Y.IdealSheafData)
    (step : ι → Y.Modules → Y.Modules)
    (assocIso : ∀ i M, step i M ≅ ((I i).invModule ⊗ (J i).module) ⊗ M)
    (d : List ι) (h : ∀ a ∈ d, (I a).IsInvertible ∧ (J a).IsInvertible) :
    (d.map I).prod.IsInvertible ∧ (d.map J).prod.IsInvertible ∧
      Nonempty (d.foldr step (𝟙_ Y.Modules) ≅ (d.map I).prod.invModule ⊗
        (d.map J).prod.module) := by
  induction d with
  | nil =>
    rw [List.map_nil, List.map_nil, List.prod_nil, one_eq_top]
    obtain ⟨e⟩ := (isInvertible_top (X := Y)).nonempty_module_tensor_invModule_iso.2
    exact ⟨isInvertible_top, isInvertible_top, ⟨e.symm⟩⟩
  | cons a d ih =>
    obtain ⟨i, j⟩ := h a List.mem_cons_self
    obtain ⟨k, l, ⟨tail⟩⟩ := ih fun b hb => h b (List.mem_cons_of_mem a hb)
    obtain ⟨split⟩ := splitFactors i j k l
    exact ⟨i.mul k, j.mul l, ⟨assocIso a _ ≪≫ whiskerLeftIso _ tail ≪≫ split.symm⟩⟩

theorem signedProductIsoOfBalance {I J K L : Y.IdealSheafData}
    (i : I.IsInvertible) (j : J.IsInvertible) (k : K.IsInvertible) (l : L.IsInvertible)
    (balance : I * L = K * J) : Nonempty (I.invModule ⊗ J.module ≅ K.invModule ⊗ L.module) := by
  obtain ⟨e⟩ := extendPair i j k
  obtain ⟨f⟩ := extendPair k l i
  have same : (I * K).invModule ⊗ (J * K).module = (K * I).invModule ⊗ (L * I).module := by
    rw [mul_comm I K, mul_comm J K, ← balance, mul_comm I L]
  exact ⟨e.symm ≪≫ eqToIso same ≪≫ f⟩

end AlgebraicGeometry.Scheme.IdealSheafData

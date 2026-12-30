/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.Algebra.Hom
public import Mathlib.Algebra.Module.Submodule.Union

/-! # Separating a finite family of points while avoiding a prescribed linear subspace -/

public section

namespace Algebra.FiniteFibre

variable {K B I : Type*} [Field K] [Infinite K] [CommRing B] [Algebra K B] [Finite I]

/-- A separating function can be chosen outside any proper linear subspace. -/
theorem exists_separating_notMem (x : I → B →ₐ[K] K) (hx : Function.Injective x)
    (U : Submodule K B) (hU : U ≠ ⊤) :
    ∃ b : B, Function.Injective (fun i => x i b) ∧ b ∉ U := by
  let J := {ij : I × I // ij.1 ≠ ij.2}
  let V : Option J → Submodule K B
    | none => U
    | some ij => LinearMap.ker ((x ij.val.1).toLinearMap - (x ij.val.2).toLinearMap)
  have hv : ∀ j, V j ≠ ⊤ := by
    rintro (_ | ij)
    · exact hU
    · intro he
      apply ij.property
      apply hx
      ext b
      have hb : b ∈ V (some ij) := he.symm ▸ Submodule.mem_top
      exact sub_eq_zero.mp (show x ij.val.1 b - x ij.val.2 b = 0 from LinearMap.mem_ker.mp hb)
  obtain ⟨b, hb⟩ := Submodule.exists_forall_notMem_of_forall_ne_top V hv
  refine ⟨b, ?_, hb none⟩
  intro i j he
  by_contra hn
  exact hb (some ⟨(i, j), hn⟩) (LinearMap.mem_ker.mpr (sub_eq_zero.mpr he))

/-- Any finite family of distinct algebraic points can be separated simultaneously. -/
theorem exists_separating (x : I → B →ₐ[K] K) (hx : Function.Injective x) [Nontrivial B] :
    ∃ b : B, Function.Injective (fun i => x i b) := by
  obtain ⟨b, hb, -⟩ := exists_separating_notMem x hx ⊥ bot_ne_top
  exact ⟨b, hb⟩

end Algebra.FiniteFibre

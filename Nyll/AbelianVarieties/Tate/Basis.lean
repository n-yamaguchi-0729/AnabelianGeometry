/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.LinearAlgebra.Basis.Defs
public import Nyll.AbelianVarieties.Tate.PrimePower
import Mathlib.GroupTheory.Torsion
import Mathlib.LinearAlgebra.StdBasis
import Nyll.ProCGroups.Abelian.AddCommGroupMemTorsionBySmulEq
import StacksFrontier.GroupTheory.TorsionCardinalityZMod
import StacksFrontier.Algebra.Group.TateModule

/-! # Tate bases via the divisible primary component

The cardinalities only control the p-primary part. Every coordinate of a Tate
sequence belongs to that subgroup, so no divisibility hypothesis on M is needed.
-/

public section

universe u

namespace TateModule

open Stacks.AbelianGroup AddCommGroup

section
variable {M : Type u} [AddCommGroup M] {p r : ℕ} [Fact p.Prime]

private noncomputable def layer (p n : ℕ) (M : Type u) [AddCommGroup M] :
    AddSubgroup.torsionBy (primaryComponent M p) ((p ^ n : ℕ) : ℤ) ≃+
      Submodule.torsionBy ℤ M ((p ^ n : ℕ) : ℤ) where
  toFun x := ⟨x.val.val, (Submodule.mem_torsionBy_iff _ _).mpr (by
    rw [natCast_zsmul]
    exact congrArg Subtype.val (AddSubgroup.torsionBy.nsmul_iff.mp x.property))⟩
  invFun y := by
    have h := (Submodule.mem_torsionBy_iff _ _).mp y.property
    rw [natCast_zsmul] at h
    exact ⟨⟨y.val, mem_primaryComponent.mpr ⟨n, h⟩⟩,
      AddSubgroup.torsionBy.nsmul_iff.mpr (Subtype.ext h)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

private theorem divisible
    (card : ∀ n : ℕ, Nat.card (Submodule.torsionBy ℤ M ((p ^ n : ℕ) : ℤ)) = (p ^ n) ^ r)
    (x : primaryComponent M p) : ∃ y : primaryComponent M p, p • y = x := by
  obtain ⟨n, killed⟩ := mem_primaryComponent.mp x.property
  obtain ⟨z, hz, eq⟩ := exists_mem_torsionBy_smul_eq_of_card_torsionBy p r n
    (fun j _ => card j) x.val ((Submodule.mem_torsionBy_iff _ _).mpr
      ((natCast_zsmul x.val (p ^ n)).trans killed))
  exact ⟨((layer p (n + 1) M).symm ⟨z, hz⟩).val, Subtype.ext eq⟩

private noncomputable def forgetPrimary (p : ℕ) [Fact p.Prime] (M : Type u) [AddCommGroup M] :
    tateModule (primaryComponent M p) p →ₗ[ℤ_[p]] TateModule p M :=
  (stacksEquiv p M).symm.toLinearMap.comp (tateModuleMap p (primaryComponent M p).subtype)

private theorem forget_bijective : Function.Bijective (forgetPrimary p M) := by
  constructor
  · intro x y h
    exact tateModule_ext fun n => Subtype.ext
      (congrArg (fun t : TateModule p M => t.val n) h)
  · intro x
    let a (n : ℕ) : primaryComponent M p := ((layer p n M).symm
      ⟨proj p M n x, proj_mem_torsionBy n x⟩).val
    let t := stacksAddEquiv p M x
    exact ⟨⟨a, mem_tateSubgroup.mpr ⟨Subtype.ext (seq_zero t),
      fun n => Subtype.ext (smul_seq_succ t n)⟩⟩, rfl⟩

end

theorem nonempty_basis_of_card_torsionBy
    (p : ℕ) [Fact p.Prime] {M : Type u} [AddCommGroup M] (r : ℕ)
    (hcard : ∀ n : ℕ, Nat.card (Submodule.torsionBy ℤ M ((p ^ n : ℕ) : ℤ)) = (p ^ n) ^ r) :
    Nonempty (Module.Basis (Fin r) ℤ_[p] (TateModule p M)) := by
    have hp : p.Prime := Fact.out
    obtain ⟨coordinates⟩ := nonempty_linearEquiv_tateModule (r := r) (divisible hcard)
      (fun n => by
        obtain ⟨e⟩ := nonempty_torsionBy_addEquiv_pi_zmod (H := M) (r := r)
          (pow_ne_zero n hp.ne_zero) (fun d hd => by
            obtain ⟨j, _, rfl⟩ := (Nat.dvd_prime_pow hp).mp hd
            exact hcard j)
        exact ⟨(layer p n M).trans e⟩)
    exact ⟨(Pi.basisFun ℤ_[p] (Fin r)).map (coordinates.symm.trans
      (LinearEquiv.ofBijective (forgetPrimary p M) forget_bijective))⟩

theorem exists_proj_eq_of_mem_torsionBy
    (p : ℕ) [Fact p.Prime] {M : Type u} [AddCommGroup M] (r : ℕ)
    (hcard : ∀ n : ℕ, Nat.card (Submodule.torsionBy ℤ M ((p ^ n : ℕ) : ℤ)) = (p ^ n) ^ r)
    (n : ℕ) (m : M) (hm : m ∈ Submodule.torsionBy ℤ M ((p ^ n : ℕ) : ℤ)) :
    ∃ x : TateModule p M, TateModule.proj p M n x = m := by
    obtain ⟨x, hx⟩ := tateReduction_surjective (divisible hcard) n ((layer p n M).symm ⟨m, hm⟩)
    exact ⟨forgetPrimary p M x, congrArg (fun a => (layer p n M a).val) hx⟩

theorem nonempty_basis_and_forall_exists_proj_eq_of_natCard_torsionBy_eq_pow
    (p : ℕ) [Fact p.Prime] (M : Type u) [AddCommGroup M] (r : ℕ)
    (hcard : ∀ n : ℕ, Nat.card (Submodule.torsionBy ℤ M ((p ^ n : ℕ) : ℤ)) = (p ^ n) ^ r) :
    Nonempty (Module.Basis (Fin r) ℤ_[p] (TateModule p M)) ∧
    ∀ (n : ℕ) (m : M), ((p ^ n : ℕ) : ℤ) • m = 0 →
      ∃ x : TateModule p M, (x : ℕ → M) n = m :=
  ⟨nonempty_basis_of_card_torsionBy p r hcard, fun n m hm =>
    exists_proj_eq_of_mem_torsionBy p r hcard n m ((Submodule.mem_torsionBy_iff _ _).mpr hm)⟩

end TateModule

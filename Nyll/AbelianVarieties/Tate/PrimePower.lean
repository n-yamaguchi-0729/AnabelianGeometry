/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import StacksFrontier.Algebra.Group.TateModule
public import Mathlib.Algebra.Module.Pi
public import Mathlib.Algebra.Module.RingHom
public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.NumberTheory.Padics.RingHoms

/-! # Prime-power coordinates on the Stacks Tate module

Use the Stacks inverse limit with the levelwise annihilation witnesses expected by
NYLL. The comparison is the identity on sequences, including for nonprime indices.
-/

@[expose] public section

universe u
open Stacks.AbelianGroup

theorem tate_levels {M : Type u} [AddCommGroup M] {p : ℕ} (x : ℕ → M) :
    (∀ n : ℕ, ((p ^ n : ℕ) : ℤ) • x n = 0 ∧ (p : ℤ) • x (n + 1) = x n) ↔
      x ∈ tateSubgroup M p := by
  constructor
  · intro h
    refine mem_tateSubgroup.mpr ⟨?_, fun n => (natCast_zsmul _ p).symm.trans (h n).2⟩
    simpa only [pow_zero, Nat.cast_one, one_smul] using (h 0).1
  · intro h n
    let t : tateModule M p := ⟨x, h⟩
    exact ⟨(natCast_zsmul _ _).trans (pow_smul_seq t n),
      (natCast_zsmul _ _).trans (smul_seq_succ t n)⟩

/-- Compatible sequences of prime-power torsion points. -/
def TateModule (p : ℕ) (M : Type u) [AddCommGroup M] : AddSubgroup (ℕ → M) :=
  (tateSubgroup M p).copy
    {x | ∀ n : ℕ, ((p ^ n : ℕ) : ℤ) • x n = 0 ∧ (p : ℤ) • x (n + 1) = x n}
    (Set.ext fun x => tate_levels x)

namespace TateModule

variable {p : ℕ} {M : Type u} [AddCommGroup M]

/-- The additive identification with the Stacks Tate module. -/
def stacksAddEquiv (p : ℕ) (M : Type u) [AddCommGroup M] :
    TateModule p M ≃+ tateModule M p where
  toFun x := ⟨x.val, (tate_levels x.val).mp x.property⟩
  invFun t := ⟨t.val, (tate_levels t.val).mpr t.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

theorem torsion (x : TateModule p M) (n : ℕ) :
    ((p ^ n : ℕ) : ℤ) • (x : ℕ → M) n = 0 :=
  (x.property n).1

theorem compat (x : TateModule p M) (n : ℕ) : ((p : ℕ) : ℤ) • (x : ℕ → M) (n + 1) = (x : ℕ → M) n :=
  (x.property n).2

theorem compat_pow (x : TateModule p M) (n k : ℕ) :
    ((p ^ k : ℕ) : ℤ) • (x : ℕ → M) (n + k) = (x : ℕ → M) n :=
  (natCast_zsmul _ _).trans (pow_smul_seq_add (stacksAddEquiv p M x) n k)

@[simp] theorem coe_add (x y : TateModule p M) : ((x + y : TateModule p M) : ℕ → M) = x + y := rfl
@[simp] theorem coe_zero : ((0 : TateModule p M) : ℕ → M) = 0 := rfl
@[simp] theorem coe_neg (x : TateModule p M) : ((-x : TateModule p M) : ℕ → M) = -x := rfl
@[simp] theorem coe_sub (x y : TateModule p M) : ((x - y : TateModule p M) : ℕ → M) = x - y := rfl

theorem apply_zero (x : TateModule p M) : (x : ℕ → M) 0 = 0 :=
  seq_zero (stacksAddEquiv p M x)

section Padic
variable [Fact p.Prime]

theorem toZModPow_eq_appr (n : ℕ) (a : ℤ_[p]) :
    PadicInt.toZModPow n a = (a.appr n : ZMod (p ^ n)) :=
  rfl

theorem scalar_coordinate (a : ℤ_[p]) (x : TateModule p M) (n : ℕ) :
    ((a.appr n : ℕ) : ℤ) • x.val n = (a • stacksAddEquiv p M x).val n := by
  rw [natCast_zsmul]
  exact nsmul_eq_nsmul_of_natCast_eq (pow_smul_seq (stacksAddEquiv p M x) n)
    (a := a.appr n) (b := (PadicInt.toZModPow n a).val)
    (by rw [ZMod.natCast_zmod_val, toZModPow_eq_appr])

theorem appr_succ_smul_eq (a : ℤ_[p]) (x : TateModule p M) (n : ℕ) :
    ((a.appr (n + 1) : ℕ) : ℤ) • (x : ℕ → M) n = ((a.appr n : ℕ) : ℤ) • (x : ℕ → M) n :=
  by
    rw [natCast_zsmul, natCast_zsmul]
    apply nsmul_eq_nsmul_of_natCast_eq (pow_smul_seq (stacksAddEquiv p M x) n)
    simpa only [toZModPow_eq_appr, RingHom.comp_apply, map_natCast] using
      DFunLike.congr_fun (PadicInt.zmod_cast_comp_toZModPow (p := p) n (n + 1) n.le_succ) a

noncomputable instance instSMul : SMul ℤ_[p] (TateModule p M) where
  smul a x := ⟨fun n => ((a.appr n : ℕ) : ℤ) • x.val n, by
    apply (tate_levels _).mpr
    rw [funext (scalar_coordinate a x)]
    exact (a • stacksAddEquiv p M x).property⟩

@[simp] theorem smul_apply (a : ℤ_[p]) (x : TateModule p M) (n : ℕ) :
    ((a • x : TateModule p M) : ℕ → M) n = ((a.appr n : ℕ) : ℤ) • (x : ℕ → M) n :=
  rfl

noncomputable instance instModule : Module ℤ_[p] (TateModule p M) :=
  Function.Injective.module ℤ_[p] (stacksAddEquiv p M).toAddMonoidHom
    (stacksAddEquiv p M).injective fun a x => tateModule_ext (scalar_coordinate a x)

/-- The linear identification with the Stacks Tate module. -/
noncomputable def stacksEquiv (p : ℕ) [Fact p.Prime] (M : Type u) [AddCommGroup M] :
    TateModule p M ≃ₗ[ℤ_[p]] tateModule M p :=
  { stacksAddEquiv p M with
    map_smul' := fun a x => tateModule_ext (scalar_coordinate a x) }

end Padic

variable (p M) in
/-- Evaluation at the specified level. -/
def proj (n : ℕ) : TateModule p M →+ M :=
  (Pi.evalAddMonoidHom (fun _ : ℕ => M) n).comp (TateModule p M).subtype

@[simp] theorem proj_apply (n : ℕ) (x : TateModule p M) : proj p M n x = (x : ℕ → M) n :=
  rfl

theorem proj_mem_torsionBy (n : ℕ) (x : TateModule p M) :
    proj p M n x ∈ Submodule.torsionBy ℤ M ((p ^ n : ℕ) : ℤ) :=
  (Submodule.mem_torsionBy_iff _ _).mpr (torsion x n)

open Submodule

theorem mem_torsionBy_add {n : ℕ} {m : M} (hm : m ∈ torsionBy ℤ M ((p ^ n : ℕ) : ℤ)) (k : ℕ) :
    m ∈ torsionBy ℤ M ((p ^ (n + k) : ℕ) : ℤ) :=
  by
    rw [mem_torsionBy_iff, pow_add, Nat.cast_mul, mul_comm, mul_smul,
      (mem_torsionBy_iff _ _).mp hm, smul_zero]

theorem smul_mem_torsionBy_of_mem_succ {n : ℕ} {m : M}
    (hm : m ∈ torsionBy ℤ M ((p ^ (n + 1) : ℕ) : ℤ)) :
    ((p : ℕ) : ℤ) • m ∈ torsionBy ℤ M ((p ^ n : ℕ) : ℤ) :=
  (mem_torsionBy_iff _ _).mpr (by
    simpa only [pow_succ, Nat.cast_mul, mul_smul] using (mem_torsionBy_iff _ _).mp hm)

theorem mem_torsionBy_one_of_smul_eq_zero {m : M} (hm : ((p : ℕ) : ℤ) • m = 0) :
    m ∈ torsionBy ℤ M ((p ^ 1 : ℕ) : ℤ) :=
  (mem_torsionBy_iff _ _).mpr (by simpa only [pow_one] using hm)

theorem smul_eq_zero_of_mem_torsionBy_one {m : M} (hm : m ∈ torsionBy ℤ M ((p ^ 1 : ℕ) : ℤ)) :
    ((p : ℕ) : ℤ) • m = 0 :=
  by simpa only [pow_one] using (mem_torsionBy_iff _ _).mp hm

variable (p M) in
/-- Multiplication by the prime between successive torsion levels. -/
def mulP (n : ℕ) : torsionBy ℤ M ((p ^ (n + 1) : ℕ) : ℤ) →+ torsionBy ℤ M ((p ^ n : ℕ) : ℤ) :=
  ((DistribSMul.toAddMonoidHom M (p : ℤ)).comp
    (torsionBy ℤ M ((p ^ (n + 1) : ℕ) : ℤ)).subtype.toAddMonoidHom).codRestrict
    (torsionBy ℤ M ((p ^ n : ℕ) : ℤ)) (fun x => smul_mem_torsionBy_of_mem_succ x.property)

@[simp] theorem coe_mulP (n : ℕ) (m : torsionBy ℤ M ((p ^ (n + 1) : ℕ) : ℤ)) :
    (mulP p M n m : M) = ((p : ℕ) : ℤ) • (m : M) :=
  rfl

variable (p M) in
/-- The kernel of the transition map is the first torsion level. -/
def kerMulPEquiv (n : ℕ) : (mulP p M n).ker ≃ torsionBy ℤ M ((p ^ 1 : ℕ) : ℤ) where
  toFun z := ⟨z.val.val, mem_torsionBy_one_of_smul_eq_zero
    (congrArg Subtype.val (AddMonoidHom.mem_ker.mp z.property))⟩
  invFun t := ⟨⟨t.val, by
    rw [Nat.add_comm n 1]
    exact mem_torsionBy_add t.property n⟩,
    AddMonoidHom.mem_ker.mpr (Subtype.ext (smul_eq_zero_of_mem_torsionBy_one t.property))⟩
  left_inv _ := rfl
  right_inv _ := rfl

end TateModule

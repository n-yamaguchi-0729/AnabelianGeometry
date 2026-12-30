/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AbelianVarieties.Tate.PrimePower

/-! # Characters of finite levels of prime-power Tate modules -/

@[expose] public section

namespace TateModule

universe u

variable {p : ℕ} {M : Type u} [AddCommGroup M]

/-- An element vanishes at level `n` exactly when it is divisible by `p ^ n`
in the Tate module. -/
theorem proj_eq_zero_iff_exists_pow_zsmul (n : ℕ) (x : TateModule p M) :
    proj p M n x = 0 ↔ ∃ y : TateModule p M, ((p ^ n : ℕ) : ℤ) • y = x := by
  constructor
  · intro hx
    let y : TateModule p M := ⟨fun k => (x : ℕ → M) (n + k), fun k =>
      ⟨(compat_pow x n k).trans hx, by simpa only [Nat.add_assoc] using compat x (n + k)⟩⟩
    refine ⟨y, Subtype.ext (funext fun k => ?_)⟩
    change ((p ^ n : ℕ) : ℤ) • (x : ℕ → M) (n + k) = (x : ℕ → M) k
    rw [Nat.add_comm n k, compat_pow]
  · rintro ⟨y, rfl⟩
    rw [map_zsmul]
    exact torsion y n

/-- Projection to the subgroup annihilated by `p ^ n`. -/
def torsionProjection (n : ℕ) :
    TateModule p M →+ Submodule.torsionBy ℤ M ((p ^ n : ℕ) : ℤ) :=
  (proj p M n).codRestrict (Submodule.torsionBy ℤ M ((p ^ n : ℕ) : ℤ)).toAddSubmonoid
    (proj_mem_torsionBy n)

/-- A character annihilated by `p ^ n` descends to the actual `n`-th torsion level
when that projection is surjective. -/
theorem exists_character_of_torsionProjection {H : Type*} [AddCommGroup H]
    (n : ℕ) (hsurj : Function.Surjective (torsionProjection (p := p) (M := M) n))
    (f : TateModule p M →+ H) (hH : ∀ a : H, ((p ^ n : ℕ) : ℤ) • a = 0) :
    ∃ g : Submodule.torsionBy ℤ M ((p ^ n : ℕ) : ℤ) →+ H,
      g.comp (torsionProjection n) = f := by
  let q := torsionProjection (p := p) (M := M) n
  have hker : q.ker ≤ f.ker := by
    intro x hx
    have hx' : proj p M n x = 0 := congrArg Subtype.val (AddMonoidHom.mem_ker.mp hx)
    obtain ⟨y, hy⟩ := (proj_eq_zero_iff_exists_pow_zsmul n x).mp hx'
    rw [AddMonoidHom.mem_ker, ← hy, map_zsmul]
    exact hH (f y)
  exact ⟨q.liftOfSurjective hsurj ⟨f, hker⟩,
    q.liftOfRightInverse_comp (Function.surjInv hsurj)
      (Function.rightInverse_surjInv hsurj) ⟨f, hker⟩⟩

/-- Reduction of a p-adic character factors through the corresponding prime-power
torsion subgroup. -/
theorem exists_padic_character_at_level [Fact p.Prime]
    (n : ℕ) (hsurj : Function.Surjective (torsionProjection (p := p) (M := M) n))
    (f : TateModule p M →+ ℤ_[p]) :
    ∃ g : Submodule.torsionBy ℤ M ((p ^ n : ℕ) : ℤ) →+ ZMod (p ^ n),
      g.comp (torsionProjection n) = (PadicInt.toZModPow n).toAddMonoidHom.comp f := by
  apply exists_character_of_torsionProjection n hsurj
  intro a
  rw [zsmul_eq_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul]

end TateModule

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AbelianVarieties.Tate.FiniteLevelCharacters
public import Nyll.AbelianVarieties.Tate.Representation

/-! # Invariant reductions of p-adic Tate characters -/

@[expose] public section

namespace TateModule

variable {p : ℕ} [Fact p.Prime] {M G : Type*} [AddCommGroup M]
variable [Monoid G] [DistribMulAction G M]

/-- The finite-level reductions of an invariant p-adic functional inherit
invariance on the actual prime-power torsion points. -/
theorem exists_invariant_padic_character_at_level
    (n : ℕ) (hsurj : Function.Surjective (torsionProjection (p := p) (M := M) n))
    (f : TateModule p M →ₗ[ℤ_[p]] ℤ_[p]) (hf : ∀ (g : G) (x : TateModule p M),
      f (rep p M G g x) = f x) :
    ∃ χ : Submodule.torsionBy ℤ M ((p ^ n : ℕ) : ℤ) →+ ZMod (p ^ n),
      (∀ x, χ (torsionProjection n x) = PadicInt.toZModPow n (f x)) ∧
      ∀ (g : G) (a b : Submodule.torsionBy ℤ M ((p ^ n : ℕ) : ℤ)),
        (b : M) = g • (a : M) → χ b = χ a := by
  obtain ⟨χ, hχ⟩ := exists_padic_character_at_level n hsurj f.toAddMonoidHom
  have hχ' (x : TateModule p M) : χ (torsionProjection n x) = PadicInt.toZModPow n (f x) :=
    DFunLike.congr_fun hχ x
  refine ⟨χ, hχ', fun g a b hab ↦ ?_⟩
  obtain ⟨x, hx⟩ := hsurj a
  have hRep : torsionProjection n (rep p M G g x) = b := by
    apply Subtype.ext
    change g • (x : ℕ → M) n = (b : M)
    exact (congrArg (fun y : M ↦ g • y) (congrArg Subtype.val hx)).trans hab.symm
  rw [← hx, ← hRep, hχ', hχ', hf]

end TateModule

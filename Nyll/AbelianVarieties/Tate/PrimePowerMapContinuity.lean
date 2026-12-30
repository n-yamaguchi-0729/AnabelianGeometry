/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AbelianVarieties.Tate.RestrictedComparison

/-! # Continuity of maps between the native prime-power Tate modules -/

@[expose] public section

noncomputable section

universe u v

namespace TateModule

open ProCGroups

/-- An additive homomorphism of point groups induces a continuous map for
the actual prime-power inverse-limit topologies. -/
theorem continuous_primePowerMap {M : Type u} {N : Type v}
    [AddCommGroup M] [AddCommGroup N] (p : ℕ) [Fact p.Prime] (f : M →+ N) :
    Continuous (TateModule.map p f) := by
  let eM := restrictedHomeomorph M p
  let eN := restrictedHomeomorph N p
  have h (x : TateModule p M) :
      eN (TateModule.map p f x) = RestrictedTateModule.map f (eM x) := by
    let p₀ : ℕ+ := ⟨p, (Fact.out : p.Prime).pos⟩
    let : Fact (Nat.Prime (p₀ : ℕ)) := inferInstanceAs (Fact p.Prime)
    exact LinearMap.congr_fun (restrictedLinearEquiv_map p₀ f) x
  have hmap : (fun x : TateModule p M => TateModule.map p f x) =
      fun x => eN.symm (RestrictedTateModule.map f (eM x)) := by
    funext x
    exact (eN.symm_apply_apply _).symm.trans (congrArg eN.symm (h x))
  change Continuous (fun x : TateModule p M => TateModule.map p f x)
  rw [hmap]
  exact eN.symm.continuous.comp ((RestrictedTateModule.continuous_map f).comp eM.continuous)

end TateModule

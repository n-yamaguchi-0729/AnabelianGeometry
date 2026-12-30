/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.Algebra.Subalgebra.Lattice
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-! # Invariants of a primitive scaling action -/

public section

noncomputable section

namespace EtaleFundamentalGroups.Kummer

universe u

/-- For a Kummer scaling action with a primitive root in the coefficients,
the fixed algebra of the full group is the equalizer for that root. -/
theorem rootScalingInvariants_eq_equalizer
    {R A : Type u} [CommRing R] [IsDomain R] [CommRing A] [Algebra R A]
    {n : ℕ} (hn : 0 < n) (ζ : rootsOfUnity n R) (hζ : IsPrimitiveRoot (ζ.val : R) n)
    (ρ : rootsOfUnity n R →* (A ≃ₐ[R] A)) :
    (⨅ g : rootsOfUnity n R, AlgHom.equalizer (ρ g).toAlgHom (AlgHom.id R A)) =
      AlgHom.equalizer (ρ ζ).toAlgHom (AlgHom.id R A) := by
  let : NeZero n := ⟨hn.ne'⟩
  ext x
  rw [Algebra.mem_iInf]
  change (∀ g, ρ g x = x) ↔ ρ ζ x = x
  refine ⟨fun h ↦ h ζ, fun h g ↦ ?_⟩
  have allPow (i : ℕ) : (ρ (ζ ^ i)) x = x := by
    induction i with
    | zero =>
      rw [pow_zero, map_one]
      rfl
    | succ i ih =>
      rw [pow_succ, map_mul]
      change ρ (ζ ^ i) (ρ ζ x) = x
      rw [h, ih]
  have hζUnit : IsPrimitiveRoot ζ.val n := IsPrimitiveRoot.coe_units_iff.mp hζ
  obtain ⟨i, _, hi⟩ := hζUnit.eq_pow_of_mem_rootsOfUnity g.property
  have hg : ζ ^ i = g := Subtype.ext hi
  exact hg ▸ allPow i

end EtaleFundamentalGroups.Kummer

/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.AlignedReduction
public import Nyll.NeukirchUchida.Positive.ConstantWeights

/-! # The automorphism of constants comparing two reductions -/

public section

namespace Nyll.NeukirchUchida.Positive

open IsLocalRing
open Horizontal (integralRoot)

variable {Ω A B : Type*} [Field Ω] [Field A] [Field B] [IsAlgClosed Ω]
    (k : Type*) [Field k] [Finite k] [Algebra k Ω] [Algebra.IsAlgebraic k Ω]
    (i : Ω →+* A) (j : Ω →+* B) {U : ValuationSubring A} {W : ValuationSubring B}

include k in
/-- The comparison of reduced coefficient systems at a fixed pair of
valuations comes from one automorphism of the common constants. -/
theorem exists_aligned_weight (e : ResidueField W ≃+* ResidueField U) :
    ∃ ρ : Ω ≃+* Ω, (∀ x, e (reduceConstants k j W (ρ x)) = reduceConstants k i U x) ∧
      ∀ (n : ℕ) [NeZero n] (r : ℕ), (∀ x : Ω, x ^ n = 1 → ρ x = x ^ r) →
        ∀ ζ : rootsOfUnity n B, e (residue W (integralRoot W ζ)) ^ r =
          residue U (integralRoot U
            (((rootsFromConstants j n).symm.trans (rootsFromConstants i n)) ζ)) := by
  obtain ⟨ρ, hρ⟩ := exists_constant_automorphism k (reduceConstants k i U)
    (e.toRingHom.comp (reduceConstants k j W))
  refine ⟨ρ, hρ, fun n _ r hr ζ ↦ ?_⟩
  obtain ⟨x, rfl⟩ := (rootsFromConstants j n).surjective ζ
  have hx : e (reduceConstants k j W (ρ x.val.val)) = reduceConstants k i U x.val.val :=
    hρ x.val.val
  rw [hr _ ((mem_rootsOfUnity' _ _).mp x.property), map_pow, map_pow] at hx
  rw [MulEquiv.trans_apply, MulEquiv.symm_apply_apply]
  exact hx

end Nyll.NeukirchUchida.Positive

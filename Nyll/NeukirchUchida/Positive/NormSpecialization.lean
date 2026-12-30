/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.PerfectionWeights
public import Nyll.NeukirchUchida.Positive.AlignedResidue

/-! # Common coefficient automorphisms for simultaneous norm specialization -/

public section

namespace Nyll.NeukirchUchida.Positive

open IsLocalRing KummerMap
open Horizontal (integralRoot)
open scoped Horizontal

variable {K L A B Ω : Type*} [Field K] [Field L] [Field A] [Field B] [Field Ω]
    [Algebra K A] [Algebra L B] [IsAlgClosure K A] [IsAlgClosure L B]
    {p d : ℕ} [Fact p.Prime] [Algebra (ZMod p) K] [Algebra (ZMod p) L]
    [IsAlgClosed Ω] [Algebra (ZMod p) Ω] [Algebra.IsAlgebraic (ZMod p) Ω]
    {φ : Gal(A/K) ≃ₜ* Gal(B/L)} {a : Ω →+* A} {b : Ω →+* B}
    (h : Horizontal.Aligned φ a b)
    (R : Type*) {E : Type*} [Field R] [Field E]
    [Algebra R K] [Algebra R E] [Algebra E A]
    {I : Type*} [Fintype I] (U : ValuationSubring A) (g : I → RingAut A)
    (σ : I → K →ₐ[R] E) (hσ : ∀ i y, algebraMap E A (σ i y) = g i (algebraMap K A y))
    (hprod : ∀ y : K, algebraMap R E (Algebra.norm R y) = ∏ i, σ i y)
    (P : ∀ i, DivisorMatch φ (U.comap (g i).toRingHom) p d)

local notation "V" => U.comap (algebraMap E A)
local notation "T" i:max => U.comap (RingEquiv.toRingHom (g i))
local notation "D" => perfectClosure L B
local notation "ι" => Units.map (RingHom.toMonoidHom (algebraMap D B))

omit [Fintype I] in
/-- The coefficient changes for an arbitrary family of matched divisors.
The automorphism at a coordinate is common to every exponent and every
input element. -/
theorem exists_residue_weights :
    ∃ ρ : I → Ω ≃+* Ω,
      (∀ i y, (P i).e (reduceConstants (ZMod p) b (P i).W (ρ i y)) =
        reduceConstants (ZMod p) a (T i) y) ∧
      ∀ (n : ℕ) [NeZero n] (r : I → ℕ),
        (∀ i x, x ^ n = 1 → ρ i x = x ^ r i) →
        ∀ i ζ, (P i).e (residue (P i).W (integralRoot (P i).W ζ)) ^ r i =
          residue (T i) (integralRoot (T i) ((coefficientsOfAligned h).roots n ζ)) := by
  choose ρ hρ he using fun i ↦ exists_aligned_weight (ZMod p) a b (P i).e
  exact ⟨ρ, hρ, fun n _ r hr i ↦ he i n (r i) (hr i)⟩

include hσ hprod in
/-- Norms of all classes transported from the opposite perfection specialize
simultaneously with the same automorphisms of the algebraic constants. -/
theorem exists_perfection_norm_specializations :
    letI : IsAlgClosed A := IsAlgClosure.isAlgClosed K
    letI : IsAlgClosed B := IsAlgClosure.isAlgClosed L
    letI := closure_perfection K A
    letI := closure_perfection L B
    letI : CharP K p := charP_of_injective_ringHom (algebraMap (ZMod p) K).injective p
    ∃ ρ : I → Ω ≃+* Ω,
      (∀ i y, (P i).e (reduceConstants (ZMod p) b (P i).W (ρ i y)) =
        reduceConstants (ZMod p) a (T i) y) ∧
      ∀ (n : ℕ) (hn : p.Coprime n) (r : I → ℕ),
        (∀ i y, y ^ n = 1 → ρ i y = y ^ r i) →
        ∀ (x : (D)ˣ) (hx : ∀ i, ι x ∈ (P i).W.unitGroup) (w : Rˣ),
          descendedNorm R K p hn ((coefficientsOfAligned h).baseSystem p x n hn) = classOf n w →
          ∀ t : U, (t : A) = algebraMap E A (algebraMap R E w) → IsUnit t →
            ∃ z : ResidueField U,
              z ∈ perfectClosure (ResidueField V) (ResidueField U) ∧
              z ^ n = (∏ i, conjugateResidue U (g i) (P i)
                ((P i).W.unitGroupMulEquiv ⟨ι x, hx i⟩ : (P i).W) ^ r i) / residue U t := by
  obtain ⟨ρ, hρ, he⟩ := exists_residue_weights h U g P
  refine ⟨ρ, hρ, fun n hn r hr x hx ↦ ?_⟩
  have := Coefficients.neZero_of_coprime p hn
  exact perfection_weighted_norm (coefficientsOfAligned h) R U g σ hσ hprod P hn r
    (he n r hr) x hx

end Nyll.NeukirchUchida.Positive

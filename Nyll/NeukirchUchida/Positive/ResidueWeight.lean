/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.AlignedResidue
public import Nyll.NeukirchUchida.Positive.Rank.DivisorMatch

/-! # The action of a matched residue isomorphism on the constants -/

@[expose] public section

noncomputable section

namespace Nyll.NeukirchUchida.Positive

open IsLocalRing
open Horizontal (integralRoot)

variable {K L A B Ω : Type*} [Field K] [Field L] [Field A] [Field B] [Field Ω]
    [Algebra K A] [Algebra L B] {p d : ℕ} [Fact p.Prime]
    [Algebra (ZMod p) K] [Algebra (ZMod p) L]
    [IsAlgClosed Ω] [Algebra (ZMod p) Ω] [Algebra.IsAlgebraic (ZMod p) Ω]
    {φ : Gal(A/K) ≃ₜ* Gal(B/L)}
    {U : ValuationSubring A} (P : DivisorMatch φ U p d) (a : Ω →+* A) (b : Ω →+* B)

/-- The coefficient automorphism belongs to a single matched place.
In particular it is independent of the extension used to form a norm. -/
def DivisorMatch.weight : Ω ≃+* Ω :=
  (exists_aligned_weight (ZMod p) a b P.e).choose

theorem DivisorMatch.weight_constants (x : Ω) :
    P.e (reduceConstants (ZMod p) b P.W (P.weight a b x)) =
      reduceConstants (ZMod p) a U x :=
  (exists_aligned_weight (ZMod p) a b P.e).choose_spec.1 x

theorem DivisorMatch.weight_roots [IsAlgClosure K A] [IsAlgClosure L B]
    (h : Horizontal.Aligned φ a b) (n : ℕ) [NeZero n] (r : ℕ)
    (hr : ∀ x, x ^ n = 1 → P.weight a b x = x ^ r) (ζ : rootsOfUnity n B) :
    P.e (residue P.W (integralRoot P.W ζ)) ^ r =
      residue U (integralRoot U ((coefficientsOfAligned h).roots n ζ)) :=
  (exists_aligned_weight (ZMod p) a b P.e).choose_spec.2 n r hr ζ

end Nyll.NeukirchUchida.Positive

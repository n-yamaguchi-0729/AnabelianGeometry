/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.MatchedNormRank
public import Nyll.NeukirchUchida.Positive.MatchedUnitSystems

/-! # Finite-rank norm representatives on a perfection -/

public section

namespace Nyll.NeukirchUchida.Positive

open IntermediateField KummerMap

universe u v w z

variable {K : Type u} {L : Type v} {A : Type w} {B : Type z}
    [Field K] [Field L] [Field A] [Field B] [Algebra K A] [Algebra L B]
    {p d : ℕ} [Fact p.Prime] [Algebra (ZMod p) K] [Algebra (ZMod p) L]
    [Algebra.EssFiniteType (ZMod p) K] [Algebra.EssFiniteType (ZMod p) L]
    [IsAlgClosure K A] [IsAlgClosure L B] [Infinite K] [Infinite L]
    (φ : Gal(A/K) ≃ₜ* Gal(B/L)) (ih : RealizationAt.{u, v, w, z} p d)
    (hK : Algebra.trdeg (ZMod p) K = ↑(d + 1)) (hL : Algebra.trdeg (ZMod p) L = ↑(d + 1))
    (c : Coefficients (onPerfections φ))

include ih hK hL in
/-- Kummer transport of any element of the opposite perfection has finite-rank
norm representatives for every transcendence basis of the original field.
The geometric input is realization in one smaller dimension. -/
theorem finiteRank_perfection_norm {k : Type*} [Field k] [Finite k] [Algebra k K]
    {s : Set K} (hs : IsTranscendenceBasis k (Subtype.val : s → K))
    (x : (perfectClosure L B)ˣ) :
    let : IsAlgClosed A := IsAlgClosure.isAlgClosed K
    let : IsAlgClosed B := IsAlgClosure.isAlgClosed L
    let _ := closure_perfection K A
    let _ := closure_perfection L B
    let : CharP K p := charP_of_injective_ringHom (algebraMap (ZMod p) K).injective p
    ∃ T : Submodule ℤ (Additive (adjoin k s)ˣ), T.FG ∧
      ∀ n hn, ∃ y : T, descendedNorm (adjoin k s) K p hn (c.baseSystem p x n hn) =
        classOf n y.val.toMul := by
  intro closedA closedB perfA perfB charK
  exact finiteRank_of_matched_units φ ih hK hL hK hs (c.baseSystem p x)
    (c.reduce_baseSystem p x) (Units.map (algebraMap (perfectClosure L B) B).toMonoidHom x)
    (fun {_} N ↦ N.baseSystem_units c x)

end Nyll.NeukirchUchida.Positive

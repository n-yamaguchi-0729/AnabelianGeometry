/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.PrimeNormRank
public import Nyll.NeukirchUchida.KummerMap.PureClasses
import Nyll.NeukirchUchida.Horizontal.Prolongation

/-! # Norms of power classes descending from a perfection -/

@[expose] public section

namespace Nyll.NeukirchUchida.Positive

open Horizontal KummerMap Divisors Filter

variable (R K : Type*) [Field R] [Field K] [Algebra R K]
    {Q : Type*} [Field Q] [Algebra K Q] [IsPurelyInseparable K Q]
    (p : ℕ) [ExpChar K p] {m n : ℕ}

/-- Descend a prime-to-characteristic class through a purely inseparable extension
before taking its norm from the original field. -/
noncomputable def descendedNorm (hn : p.Coprime n) : Classes n Q →* Classes n R :=
  (classNorm R n).comp (pureEquiv K Q p hn).symm.toMonoidHom

@[simp]
theorem descendedNorm_pureEquiv (hn : p.Coprime n) (x : Classes n K) :
    descendedNorm R K p hn (pureEquiv K Q p hn x) = classNorm R n x := by
  change classNorm R n ((pureEquiv K Q p hn).symm _) = _
  rw [MulEquiv.symm_apply_apply]

/-- The norm after descending commutes with restriction of the exponent. -/
theorem reduce_descendedNorm (hm : p.Coprime m) (hn : p.Coprime n) (d : m ∣ n)
    (x : Classes n Q) :
    reduce d (descendedNorm R K p hn x) = descendedNorm R K p hm (reduce d x) := by
  obtain ⟨z, rfl⟩ := (pureEquiv K Q p hn).surjective x
  obtain ⟨b, rfl⟩ := classOf_surjective n z
  rw [descendedNorm_pureEquiv, classNorm_classOf, reduce_classOf]
  exact (descendedNorm_pureEquiv R K (Q := Q) p hm (classOf m b)).symm

variable [FiniteDimensional R K] [Fact p.Prime] [CharP R p]

/-- Prime-to-characteristic classes on a perfection have finite-rank norm
representatives if their support above the prime divisors is finite. -/
theorem finiteRank_descendedNorm (P : Type*) [CommRing P] [IsDomain P]
    [UniqueFactorizationMonoid P] [NormalizationMonoid P] [Finite Pˣ]
    [Algebra P R] [IsFractionRing P R]
    (a : ∀ n : ℕ, p.Coprime n → Classes n Q)
    (ha : ∀ m n hm hn (d : m ∣ n), reduce d (a n hn) = a m hm)
    (h : ∀ᶠ q : PrimeIndex P in cofinite, ∀ U : ValuationSubring Q,
      (U.comap (algebraMap K Q)).comap (algebraMap R K) = (place R q).valuationSubring →
      ∀ n hn, a n hn ∈ unitClasses U n) :
    ∃ M : Submodule ℤ (Additive Rˣ), M.FG ∧
      ∀ n hn, ∃ y : M, descendedNorm R K p hn (a n hn) = classOf n y.val.toMul := by
  refine finiteRank_norm_of_primes P R
    (fun n hn ↦ (pureEquiv K Q p hn).symm (a n hn)) ?_ ?_
  · intro m n hm hn d
    rw [reduce_pureEquiv_symm, ha m n hm hn d]
  refine h.mono fun q hq V hV n hn ↦ ?_
  obtain ⟨U, hu⟩ := prolong (A := Q) V
  rw [← hu] at hV ⊢
  rw [← pureEquiv_mem_unitClasses_iff K Q p hn, MulEquiv.apply_symm_apply]
  exact hq U hV n hn

end Nyll.NeukirchUchida.Positive

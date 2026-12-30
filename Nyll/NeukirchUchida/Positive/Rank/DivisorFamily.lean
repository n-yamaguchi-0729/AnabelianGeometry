/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.Rank.DivisorMatch
public import Nyll.NeukirchUchida.Positive.Rank.DivisorBase

/-! # Escape of the matched places from each fixed divisor -/

public section

namespace Nyll.NeukirchUchida.Positive

open Filter

variable {ι K L A B : Type*} [Field K] [Field L] [Field A] [Field B]
    [Algebra K A] [Algebra L B] {φ : Gal(A/K) ≃ₜ* Gal(B/L)}
    {p d : ℕ} [Fact p.Prime] [Algebra (ZMod p) K] [Algebra (ZMod p) L]
    [Algebra.EssFiniteType (ZMod p) K] [Algebra.EssFiniteType (ZMod p) L]
    [IsAlgClosure K A] [IsAlgClosure L B] [Infinite K] [Infinite L]

/-- The induced place downstairs is independent of the prolongation
and the representative of the residue isomorphism. -/
theorem DivisorMatch.place_eq {U V : ValuationSubring A}
    (P : DivisorMatch φ U p d) (Q : DivisorMatch φ V p d) :
    P.place = Q.place ↔ U.comap (algebraMap K A) = V.comap (algebraMap K A) := by
  have hP := (divisorialEquiv_eq_iff (ZMod p) (ZMod p) φ
    ⟨U, P.left⟩ ⟨P.W, P.right⟩).mpr P.decomp
  have hQ := (divisorialEquiv_eq_iff (ZMod p) (ZMod p) φ
    ⟨V, Q.left⟩ ⟨Q.W, Q.right⟩).mpr Q.decomp
  constructor
  · intro h
    have h' := divisorialEquiv_comap (ZMod p) (ZMod p) φ.symm
      ⟨P.W, P.right⟩ ⟨Q.W, Q.right⟩ h
    rw [← divisorialEquiv_symm, ← hP, ← hQ, Equiv.symm_apply_apply, Equiv.symm_apply_apply] at h'
    exact h'
  intro h
  have h' := divisorialEquiv_comap (ZMod p) (ZMod p) φ ⟨U, P.left⟩ ⟨V, Q.left⟩ h
  rw [hP, hQ] at h'
  exact h'

/-- A family which is eventually trivial on each nonzero source
element cannot concentrate on a single target place. -/
theorem escape_places {U : ι → ValuationSubring A} {u : Ultrafilter ι}
    (P : ∀ i, DivisorMatch φ (U i) p d)
    (he : ∀ x : Kˣ, ∀ᶠ i in u, x ∈ ((U i).comap (algebraMap K A)).unitGroup)
    (Z : ValuationSubring L) : ∀ᶠ i in u, (P i).place ≠ Z := by
  by_contra hn
  have hz : ∀ᶠ i in u, (P i).place = Z := Ultrafilter.frequently_iff_eventually.mp hn
  obtain ⟨j, rfl⟩ := hz.exists
  apply (P j).left.1
  apply top_unique
  intro x _
  by_cases hx : x = 0
  · subst x
    exact (ValuationSubring.comap _ _).zero_mem
  obtain ⟨i, hi, hi'⟩ := (hz.and (he (Units.mk0 x hx))).exists
  rw [(DivisorMatch.place_eq (P i) (P j)).mp hi] at hi'
  exact (Horizontal.unit_at_iff.mp hi').1

end Nyll.NeukirchUchida.Positive

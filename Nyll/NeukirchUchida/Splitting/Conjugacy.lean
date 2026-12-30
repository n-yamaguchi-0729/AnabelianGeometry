/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Splitting.Inclusion
public import Nyll.NeukirchUchida.ArithmeticPlaces.Rational

/-!
# From decomposition-group membership to conjugation

For two open embeddings in the absolute Galois group of ℚ we only test
whether an element fixes *some* prime above each rational prime. There
is no choice of matching primes or of compatible Frobenius elements.
-/

public section

open NumberField Filter Ideal MulAction
open scoped Pointwise

namespace Nyll.NeukirchUchida.Splitting

variable {A : Type*} [Field A] [CharZero A] [IsAlgClosure ℚ A]
    {H : Type*} [Group H] [TopologicalSpace H]

private theorem membership (i j : H →* Gal(A/ℚ)) (hi : IsOpenMap i)
    (hcj : Continuous j) (hii : Function.Injective i)
    (M : OpenNormalSubgroup Gal(A/ℚ)) (hM : M.toSubgroup ≤ i.range)
    (h : ∀ᶠ n : ℕ in cofinite, ∀ x : H,
      (∃ P : Ideal (𝓞 A), P.IsPrime ∧ absNorm (P.under ℤ) = n ∧ i x ∈ stabilizer Gal(A/ℚ) P) →
       ∃ P : Ideal (𝓞 A), P.IsPrime ∧ absNorm (P.under ℤ) = n ∧ j x ∈ stabilizer Gal(A/ℚ) P) :
    ∀ x : H, i x ∈ M → j x ∈ M := by
  let U : OpenSubgroup Gal(A/ℚ) :=
    ⟨(M.toSubgroup.comap j).map i, hi _ (M.isOpen.preimage hcj)⟩
  have hle : M.toSubgroup ≤ U.toSubgroup := by
    apply le_of_splitsAt
    filter_upwards [h] with n hn hs P hp hP g hg
    obtain ⟨x, rfl⟩ := hM (hs P hp hP hg)
    obtain ⟨Q, hq, hQ, hx⟩ := hn x ⟨P, hp, hP, hg⟩
    exact ⟨x, hs Q hq hQ hx, rfl⟩
  intro x hx
  obtain ⟨y, hy, he⟩ := hle hx
  exact hii he ▸ (show j y ∈ M from hy)

/-- The rational decomposition-group tests characterize conjugacy of open embeddings. -/
theorem conjugate_of_stabilizers (i j : H →* Gal(A/ℚ))
    (hi : IsOpenMap i) (hj : IsOpenMap j) (hci : Continuous i) (hcj : Continuous j)
    (hii : Function.Injective i) (hji : Function.Injective j)
    (h : ∀ᶠ n : ℕ in cofinite, ∀ x : H,
      (∃ P : Ideal (𝓞 A), P.IsPrime ∧ absNorm (P.under ℤ) = n ∧ i x ∈ stabilizer Gal(A/ℚ) P) ↔
      (∃ P : Ideal (𝓞 A), P.IsPrime ∧ absNorm (P.under ℤ) = n ∧ j x ∈ stabilizer Gal(A/ℚ) P)) :
    ∃ g : Gal(A/ℚ), ∀ x, j x = g * i x * g⁻¹ := by
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    (hi.isOpen_range.inter hj.isOpen_range) ⟨⟨1, map_one _⟩, ⟨1, map_one _⟩⟩
  have hiN : N.toSubgroup ≤ i.range := fun _ hg ↦ (hN hg).1
  have hjN : N.toSubgroup ≤ j.range := fun _ hg ↦ (hN hg).2
  refine ArithmeticPlaces.conjugate_of_normal_membership i j N hiN fun M hM x ↦ ⟨?_, ?_⟩
  · exact membership i j hi hcj hii M (le_trans hM hiN)
      (h.mono fun _ hn y ↦ (hn y).mp) x
  · exact membership j i hj hci hji M (le_trans hM hjN)
      (h.mono fun _ hn y ↦ (hn y).mpr) x

end Nyll.NeukirchUchida.Splitting

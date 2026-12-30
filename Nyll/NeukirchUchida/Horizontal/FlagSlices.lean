/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Horizontal.IntrinsicDimension
public import Nyll.NeukirchUchida.Horizontal.UnitTransport
import Mathlib.Order.Filter.Bases.Finite

/-!
# Reconstruction using full flags

Matching the decomposition groups and testing integrality on both sides
are consequences of the Galois isomorphism and finite multiplicative rank.
-/

public section

namespace Nyll.NeukirchUchida.Horizontal

open Filter IsLocalRing KummerMap Nyll.NeukirchUchida.Cyclotomic

variable {K L A B Ω : Type*} [Field K] [Field L] [Field A] [Field B]
    [Algebra K A] [Algebra L B] [CharZero K] [CharZero L] [CharZero A]
    [IsAlgClosure K A] [IsAlgClosure L B]
    [Algebra.EssFiniteType ℚ K] [Algebra.EssFiniteType ℚ L]
    [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω] {i : Ω →+* A} {j : Ω →+* B}
    {φ : Gal(A/K) ≃ₜ* Gal(B/L)}

/-- The finite-rank condition at the base alone gives simultaneous slices. -/
theorem Aligned.hasSlices (h : Aligned φ i j) (h₄ : ∀ g : Gal(B/L), Fixes g 4)
    (hr : ∀ x : (imageFixedField φ ⊤)ˣ, FiniteRankReps (fun n hn ↦
      kummerClasses φ ⊤ (compareRoots i j) (h.equivariant ⊤) n hn x)) :
    HasSlices φ := by
  intro t ht s hs u hu
  obtain ⟨d, hd⟩ := Cardinal.lt_aleph0.mp (trdeg_lt_aleph0 ℚ K)
  have hL : Algebra.trdeg ℚ L = d := by
    simpa only [hd, Cardinal.lift_natCast, Cardinal.lift_eq_natCast_iff] using
      (trdeg_eq_of_iso φ).symm
  obtain _ | d := d
  · have := trdeg_eq_zero_iff.mp (hd.trans Nat.cast_zero)
    have := Algebra.IsAlgebraic.trans ℚ K A
    exact (ht (Algebra.IsAlgebraic.isAlgebraic t)).elim
  let I := {P : Matched φ // ∀ x : Lˣ,
    FixedRadicals φ P.U ⊤ (algebraMap L B x) → algebraMap L B x ∈ P.W}
  let b (x : A) : Set I := {P | x ∈ P.val.U}
  let 𝓕 := ⨅ x, Filter.principal (b x)
  have hA (x : A) : ∀ᶠ P in 𝓕, x ∈ P.val.U :=
    (show 𝓕 ≤ principal (b x) from iInf_le _ x) (mem_principal_self (b x))
  have hB : ∀ᶠ P in 𝓕, ∀ x ∈ u, x ∈ P.val.W := (eventually_all_finite hu).mpr fun x _ ↦
    h.transfer_integral hr (fun P : I ↦ P.val) (fun P : I ↦ P.property) hA x
  obtain ⟨r, hr, hctrl⟩ := (hasBasis_iInf_principal_finite b).eventually_iff.mp hB
  filter_upwards [eventually_full_flags K hd ht (hs.union hr)] with k hk
  obtain ⟨U, hU, ht, hmem⟩ := hk
  obtain ⟨P, rfl, hP⟩ := h.match_flag h₄ hU hL.le
  refine ⟨P, ht, fun _ hx ↦ hmem (.inl hx), fun x hx ↦ @hctrl ⟨P, hP⟩ ?_ x hx⟩
  exact Set.mem_iInter₂.mpr fun y hy ↦ hmem (.inr hy)

/-- No separately matched places are required for reconstruction. -/
theorem Aligned.realization_of_rank (h : Aligned φ i j) (h₄ : ∀ g : Gal(B/L), Fixes g 4)
    (hd : Algebra.trdeg ℚ K ≠ 0)
    (hr : ∀ (H : OpenSubgroup Gal(A/K)) (x : (imageFixedField φ H)ˣ),
      FiniteRankReps (fun n hn ↦ kummerClasses φ H (compareRoots i j) (h.equivariant H) n hn x)) :
    ∃! E : B ≃+* A, ∀ (g : Gal(A/K)) (x : B), φ g x = E.symm (g (E x)) :=
  (realization_iff_finiteRank φ j hd).mpr ⟨h.hasSlices h₄ (hr ⊤), i, h, hr⟩

end Nyll.NeukirchUchida.Horizontal

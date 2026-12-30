/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Horizontal.FullFlag
public import Nyll.NeukirchUchida.Horizontal.MaximalRank
public import Nyll.NeukirchUchida.Rigid.FlagTransport

/-!
# Transport at number field flags

The group-theoretic test locates a target place. At full rank this target
has number field residue and transported inertia detects the units.
-/

public section

namespace Nyll.NeukirchUchida.Horizontal

open Filter IsLocalRing IntermediateField KummerMap Nyll.NeukirchUchida.Cyclotomic

variable {K L A B Ω : Type*} [Field K] [Field L] [Field A] [Field B]
    [Algebra K A] [Algebra L B] [CharZero K] [CharZero L]
    [IsAlgClosure K A] [IsAlgClosure L B] [FinTrdeg ℚ L]
    [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω] (i : Ω →+* A) (j : Ω →+* B)
    (φ : Gal(A/K) ≃ₜ* Gal(B/L)) {U : ValuationSubring A} {d : ℕ}

include i j in
/-- A flag admits a horizontal target satisfying the decomposition inclusion
and the dyadic inertia condition. -/
theorem FullFlag.transport (h : FullFlag K U d) (h₄ : ∀ g : Gal(B/L), Fixes g 4) :
    ∃ W : ValuationSubring B, CharZero (ResidueField W) ∧
      (∀ g ∈ U.decompositionSubgroup K, φ g ∈ W.decompositionSubgroup L) ∧
      SendsDyadic φ U W := by
  have := h.1
  have : CharZero (ResidueField U) := charZero_of_injective_algebraMap
    (algebraMap (ResidueField (U.comap (algebraMap K A))) (ResidueField U)).injective
  have : CharZero B := charZero_of_injective_algebraMap (algebraMap L B).injective
  obtain ⟨W, _, hc, hd, hi⟩ := Rigid.horizontal_inertia U i j φ (Rigid.open_image K i U)
    h.indivisible (fun g _ ↦ h₄ (φ g))
  exact ⟨W, hc, hd, fun _ hg n _ hu he ↦ Rigid.fixes_unit_radical hi hg hu (n := n) he⟩

include i j φ in
/-- The source rank bounds the target transcendence degree from below. -/
theorem FullFlag.le_trdeg (h : FullFlag K U d) (h₄ : ∀ g : Gal(B/L), Fixes g 4) :
    d ≤ Algebra.trdeg ℚ L := by
  have := h.1
  have : CharZero (ResidueField U) := charZero_of_injective_algebraMap
    (algebraMap (ResidueField (U.comap (algebraMap K A))) (ResidueField U)).injective
  obtain ⟨H, x, hx⟩ := h.level
  obtain ⟨W, hc, _, hi⟩ := h.transport i j φ h₄
  exact (hi.full_rank H hx).1

variable {φ i j}

/-- At equal transcendence degree, full flags admit matched number field
places that detect units through the dyadic radical action. -/
theorem Aligned.match_flag (h : Aligned φ i j) (h₄ : ∀ g : Gal(B/L), Fixes g 4)
    (hu : FullFlag K U d) (hd : Algebra.trdeg ℚ L ≤ d) :
    ∃ P : Matched φ, P.U = U ∧
      ∀ x : Lˣ, FixedRadicals φ P.U ⊤ (algebraMap L B x) → algebraMap L B x ∈ P.W := by
  have := hu.1
  have : CharZero (ResidueField U) := charZero_of_injective_algebraMap
    (algebraMap (ResidueField (U.comap (algebraMap K A))) (ResidueField U)).injective
  obtain ⟨H, x, hx⟩ := hu.level
  obtain ⟨W, hc, hD, hi⟩ := hu.transport i j φ h₄
  obtain ⟨ha, he⟩ := hi.detects H hx hd
  have := h.numberField_of_decomp U W hD
  exact ⟨⟨U, W, hD⟩, rfl, he⟩

end Nyll.NeukirchUchida.Horizontal

/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Horizontal.Support
public import Nyll.NeukirchUchida.Horizontal.InertiaTransport

/-!
# Reconstruction from horizontal decomposition and inertia groups

In a family of divisors with no divisible torsion in the class groups of
the open subsets, transport of inertia supplies the geometric representatives
needed for reconstruction. No Kummer representatives are assumed.
-/

@[expose] public section

namespace Nyll.NeukirchUchida.Horizontal

open Filter IntermediateField IsLocalRing KummerMap WithZero

variable {K L A B : Type*} [Field K] [Field L] [Field A] [Field B]
    [Algebra K A] [Algebra L B] [CharZero K]

/-- A family of divisors detecting nonconstants, with no divisible torsion
in the order quotient after excluding any finite set. -/
def SeparatingDivisors (s : Set (Valuation K ℤᵐ⁰)) : Prop :=
  (∀ x : Kˣ, (∀ v ∈ s, v x = 1) → IsAlgebraic ℚ (x : K)) ∧
    ∀ t : Set (Valuation K ℤᵐ⁰), t.Finite →
      NoDivisibleTorsion (((s \ t : Set (Valuation K ℤᵐ⁰)) → ℤ) ⧸ (orders (s \ t)).range)

/-- Transport of the inertia groups for the divisors of a finite level.
Each element of the second base field is integral outside a finite set. -/
def DivisorialInertia (φ : Gal(A/K) ≃ₜ* Gal(B/L)) (H : OpenSubgroup Gal(A/K)) : Prop :=
  ∃ s : Set (Valuation (fixedField H.toSubgroup) ℤᵐ⁰), SeparatingDivisors s ∧
    ∃ (U : s → ValuationSubring A) (W : s → ValuationSubring B),
      (∀ v, (U v).comap (algebraMap (fixedField H.toSubgroup) A) = v.val.valuationSubring ∧
        CharZero (ResidueField (U v)) ∧ CharZero (ResidueField (W v)) ∧
        SendsInertia φ (U v) (W v)) ∧
      ∀ x : L, ∀ᶠ v in cofinite, algebraMap L B x ∈ W v

variable {Ω : Type*} [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω]
    [CharZero L] [IsAlgClosure K A] [IsAlgClosure L B]
    {φ : Gal(A/K) ≃ₜ* Gal(B/L)} {i : Ω →+* A} {j : Ω →+* B}

/-- Divisorial inertia controls the support of the induced power classes
and therefore gives finite multiplicative rank. -/
theorem DivisorialInertia.finiteRank {H : OpenSubgroup Gal(A/K)}
    (hd : DivisorialInertia φ H) (h : Aligned φ i j) (x : (imageFixedField φ H)ˣ) :
    FiniteRankReps (fun n hn ↦ kummerClasses φ H (compareRoots i j) (h.equivariant H) n hn x) := by
  obtain ⟨s, ⟨hsep, hc⟩, U, W, hu, hw⟩ := hd
  let b := ((x : imageFixedField φ H) : B)
  have hv : ∀ᶠ v in cofinite, (W v).valuation b = 1 := by
    filter_upwards [eventually_integral_algebraic L hw b, eventually_integral_algebraic L hw b⁻¹]
      with v hv hi
    exact le_antisymm (((W v).valuation_le_one_iff _).mpr hv)
      (((W v).valuation.one_le_val_iff (coe_unit_ne_zero x)).mpr
        (((W v).valuation_le_one_iff _).mpr hi))
  let t := Subtype.val '' {v : s | (W v).valuation b ≠ 1}
  have ht : t.Finite := (eventually_cofinite.mp hv).image _
  apply finiteRankReps_of_unramified ht _ (hc t ht) (h.coherent H x)
  · intro n hn
    have : NeZero n := ⟨hn⟩
    obtain ⟨y, hy⟩ := (h.equivariant H n).exists_unit x
    refine ⟨y, ((h.equivariant H n).equiv_apply_iff x y).mpr hy, ?_⟩
    rintro v ⟨hs, hnt⟩
    let u : s := ⟨v, hs⟩
    obtain ⟨he, hU, hW, hI⟩ := hu u
    have hunit : (W u).valuation b = 1 := Classical.byContradiction fun hn ↦ hnt ⟨u, hn, rfl⟩
    exact hI.dvd_order hy hunit he
  · intro y hy
    apply hsep
    intro v hv
    exact hy v (or_iff_not_imp_right.mpr fun h ↦ ⟨hv, h⟩)

/-- For positive transcendence degree, aligned constants and the indicated
decomposition and inertia comparisons suffice for unique realization. -/
theorem realization_of_inertia [CharZero A] [Algebra.EssFiniteType ℚ K]
    (hd : Algebra.trdeg ℚ K ≠ 0) (h : Aligned φ i j) (hs : HasSlices φ)
    (hi : ∀ H : OpenSubgroup Gal(A/K), DivisorialInertia φ H) :
    ∃! E : B ≃+* A, ∀ (g : Gal(A/K)) (x : B), φ g x = E.symm (g (E x)) :=
  (realization_iff_finiteRank φ j hd).mpr ⟨hs, i, h, fun H x ↦ (hi H).finiteRank h x⟩

end Nyll.NeukirchUchida.Horizontal

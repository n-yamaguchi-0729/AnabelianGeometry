/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Horizontal.SquareRatios
public import Nyll.NeukirchUchida.Horizontal.ValueParity

/-! # Escaping families and specialization of limiting units -/

@[expose] public section

namespace Nyll.NeukirchUchida.Horizontal

open Filter IsLocalRing ValuationSubring IntermediateField Module

variable {ι K L A B : Type*} [Field K] [Field L] [Field A] [Field B]
    [Algebra K A] [Algebra L B] {φ : Gal(A/K) ≃ₜ* Gal(B/L)} {d : ℕ}
    {U : ι → ValuationSubring A} {u : Ultrafilter ι}

/-- The matched place downstairs. -/
noncomputable abbrev DivisorMatch.place {T : ValuationSubring A} (p : DivisorMatch φ T d) :=
  p.W.comap (algebraMap L B)

variable [CharZero K] [CharZero L] [IsAlgClosure K A] [IsAlgClosure L B]

/-- Escape from each source divisor, tested by units, forces the matched
places to escape from each fixed target place. -/
theorem escape_places (P : ∀ i, DivisorMatch φ (U i) d)
    (he : ∀ x : Kˣ, ∀ᶠ i in u, x ∈ ((U i).comap (algebraMap K A)).unitGroup)
    (Z : ValuationSubring L) : ∀ᶠ i in u, (P i).place ≠ Z := by
  have : CharZero A := charZero_of_injective_algebraMap (algebraMap K A).injective
  have : CharZero B := charZero_of_injective_algebraMap (algebraMap L B).injective
  by_contra hn
  have hz : ∀ᶠ i in u, (P i).place = Z := Ultrafilter.frequently_iff_eventually.mp hn
  obtain ⟨j, rfl⟩ := hz.exists
  have hnt : (P j).place ≠ ⊤ := mt (eq_top_of_comap_eq_top (P j).W) (P j).coatom.1
  obtain ⟨y, hy⟩ := (P j).basis.indivisible hnt
  obtain ⟨x, hx⟩ := exists_squarePair_left φ (KummerMap.squareRoots B A) y
  obtain ⟨i, hi, h⟩ := (hz.and (he x)).exists
  have := (P i).char
  have : CharZero (ResidueField (P i).W) := charZero_of_injective_algebraMap
    (algebraMap (ResidueField (P i).place) (ResidueField (P i).W)).injective
  have : CharZero (ResidueField (U i)) := RingHom.charZero (P i).e.symm.toRingHom
  apply hy 2 one_lt_two
  change EvenAt (P j).place y
  rw [← hi]
  exact hx.even (P i).reverse h

omit [IsAlgClosure L B] in
/-- A unit at the limit specializes to a nonzero relative constant in
almost every residue field. -/
theorem constant_of_limit_unit (Z : ι → ValuationSubring L)
    (F : IntermediateField ℚ L)
    (ha : Algebra.IsAlgebraic (ResidueField ((limitRing u Z).comap (algebraMap F L)))
      (ResidueField (limitRing u Z))) {b : Lˣ} (h : b ∈ (limitRing u Z).unitGroup) :
    ∀ᶠ i in u, ∃ v : Z i, (v : L) = b ∧ IsUnit v ∧ residue _ v ∈ fiberConstants F (Z i) := by
  have h₁ := eventual_algebraic_residue F (unit_at_iff.mp h).1
    (Algebra.IsAlgebraic.isAlgebraic _)
  filter_upwards [h₁, limit_unit h] with i hi hu
  obtain ⟨hv, he⟩ := hi
  refine ⟨⟨b, hv⟩, rfl, ?_, mem_algebraicClosure_iff.mpr he⟩
  exact ⟨⟨⟨b, hv⟩, ⟨_, (unit_at_iff.mp hu).2⟩, Subtype.ext (mul_inv_cancel₀ b.ne_zero),
    Subtype.ext (inv_mul_cancel₀ b.ne_zero)⟩, rfl⟩

end Nyll.NeukirchUchida.Horizontal

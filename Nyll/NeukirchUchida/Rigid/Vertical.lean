/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Rigid.Invariant
public import Nyll.NeukirchUchida.Horizontal.Constants
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.RingTheory.Ideal.Pointwise

/-!
# Restricting a vertical valuation to the algebraic integers

The kernel of reduction on the algebraic integers is nonzero whenever
the chosen valuation has positive residue characteristic. Preservation of
the valuation implies preservation of this prime.
-/

public section

namespace Nyll.NeukirchUchida.Rigid

open NumberField IsLocalRing MulAction
open scoped Pointwise

variable {K A Ω : Type*} [Field K] [Field A] [Algebra K A] [Field Ω] [CharZero Ω]

/-- Every positive residue characteristic valuation yields a nonzero prime of the
algebraic integers preserved by every compatible automorphism of the constants. -/
theorem exists_center (i : Ω →+* A) (U : ValuationSubring A) (hc : ¬CharZero (ResidueField U)) :
    ∃ P : Ideal (𝓞 Ω), P.IsPrime ∧ P.under ℤ ≠ ⊥ ∧ ∀ (g : Gal(A/K)) (s : Gal(Ω/ℚ)),
      (∀ x : Ω, g (i x) = i (s x)) → g ∈ U.decompositionSubgroup K →
      s ∈ stabilizer Gal(Ω/ℚ) P := by
  let j : 𝓞 Ω →+* A := i.comp (algebraMap (𝓞 Ω) Ω)
  have hj (x : 𝓞 Ω) : j x ∈ U := by
    have hint : IsIntegral U (j x) := (map_isIntegral_int i x.property).tower_top
    obtain ⟨y, hy⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral hint
    rw [← hy]
    exact y.property
  let r := (residue U).comp (j.codRestrict U hj)
  let P := RingHom.ker r
  have hp : P.under ℤ ≠ ⊥ := by
    intro h
    let f := r.comp (algebraMap ℤ (𝓞 Ω))
    have hin : Function.Injective f := (RingHom.injective_iff_ker_eq_bot f).mpr h
    apply hc
    constructor
    intro a b e
    exact Int.ofNat_inj.mp (hin (by simpa only [map_natCast] using e))
  refine ⟨P, RingHom.ker_isPrime r, hp, fun g s he hg ↦ ?_⟩
  have hm (x : 𝓞 Ω) : x ∈ P ↔ i (x : Ω) ∈ U.nonunits :=
    (residue_eq_zero_iff ((j.codRestrict U hj) x)).trans U.coe_mem_nonunits_iff.symm
  have he' (x : 𝓞 Ω) : s • x ∈ P ↔ x ∈ P := by
    rw [hm, hm]
    change i (s x) ∈ U.nonunits ↔ _
    rw [← he]
    refine ⟨fun h ↦ ?_, maps_nonunits hg⟩
    have hh := maps_nonunits ((U.decompositionSubgroup K).inv_mem hg) h
    exact (g.symm_apply_apply _ : g⁻¹ (g (i x)) = i x) ▸ hh
  rw [← Subgroup.inv_mem_iff, mem_stabilizer_iff]
  ext x
  exact Ideal.mem_inv_pointwise_smul_iff.trans (he' x)

/-- A nontrivial valuation of an algebraic closure of the rationals fixes
a nonzero prime on the ring of algebraic integers. -/
theorem arithmetic_center [IsAlgClosure ℚ Ω] (U : ValuationSubring Ω) (hn : U ≠ ⊤) :
    ∃ P : Ideal (𝓞 Ω), P.IsPrime ∧ P.under ℤ ≠ ⊥ ∧
      U.decompositionSubgroup ℚ ≤ stabilizer Gal(Ω/ℚ) P := by
  have hc : ¬CharZero (ResidueField U) := by
    intro h
    exact hn (top_unique fun x _ ↦ Horizontal.constant_mem (RingHom.id Ω) U x)
  obtain ⟨P, hp, hne, he⟩ := exists_center (K := ℚ) (RingHom.id Ω) U hc
  exact ⟨P, hp, hne, fun g hg ↦ he g g (fun _ ↦ rfl) hg⟩

end Nyll.NeukirchUchida.Rigid

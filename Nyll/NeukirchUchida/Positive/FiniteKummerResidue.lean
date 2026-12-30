/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.KummerMap.FiniteSpecialization
public import Nyll.NeukirchUchida.Positive.KummerReduction
public import Nyll.NeukirchUchida.Positive.Rank.ResidueLift
public import Nyll.NeukirchUchida.Positive.Rank.FullEquivalence

/-! # Multiplicative residue transport at all finite levels of full-rank valuations -/

public section

namespace Nyll.NeukirchUchida.Positive

open IsLocalRing KummerMap IntermediateField

private theorem finite_residue_extension (K : Type*) [Field K] {F : Type*} [Field F]
    [Algebra K F] [FiniteDimensional K F] (U : ValuationSubring F)
    [Finite (ResidueField (U.comap (algebraMap K F)))] : Finite (ResidueField U) := by
  let V := U.comap (algebraMap K F)
  have : V.valuation.HasExtension U.valuation :=
    ⟨(U.valuation_comap_isEquiv (algebraMap K F)).symm⟩
  have := Valuation.finiteDimensional_residueField V.valuation U.valuation
  have : Finite (ResidueField V.valuation.valuationSubring) := by
    rw [V.valuationSubring_valuation]
    infer_instance
  rw [← U.valuationSubring_valuation]
  exact Module.finite_of_finite (ResidueField V.valuation.valuationSubring)

variable {K A : Type*} [Field K] [Field A] [Algebra K A] [IsAlgClosure K A]
    {U : ValuationSubring A}

local notation "P" => perfectClosure K A

/-- A finite residue stays finite at every finite extension of the perfection. -/
theorem finite_residue_fixedField (p : ℕ) [Fact p.Prime] [CharP K p]
    [Finite (ResidueField (U.comap (algebraMap K A)))] (H : OpenSubgroup Gal(A/P)) :
    Finite (ResidueField (U.comap (algebraMap (fixedField H.toSubgroup) A))) := by
  have : IsAlgClosed A := IsAlgClosure.isAlgClosed K
  have := closure_perfection K A
  obtain ⟨e⟩ := residue_perfection_of_finite (K := K) (U := U) (p := p)
  have : Finite (ResidueField (U.comap (algebraMap P A))) :=
    Finite.of_injective e.symm e.symm.injective
  let F := fixedField H.toSubgroup
  have : FiniteDimensional P F := finiteDimensional_fixedField_of_isOpen _ H.isOpen
  have : Finite (ResidueField ((U.comap (algebraMap F A)).comap (algebraMap P F))) :=
    inferInstanceAs (Finite (ResidueField (U.comap (algebraMap P A))))
  exact finite_residue_extension P (U.comap (algebraMap F A))

variable {L B : Type*} [Field L] [Field B] [Algebra L B] [IsAlgClosure L B]
    [Infinite K] [Infinite L] (k l : Type*) [Field k] [Field l] [Finite k] [Finite l]
    [Algebra k K] [Algebra l L] [Algebra.EssFiniteType k K] [Algebra.EssFiniteType l L]
    {φ : Gal(A/K) ≃ₜ* Gal(B/L)} {W : ValuationSubring B}

local notation "ψ" => onPerfections φ

variable (H : OpenSubgroup Gal(A/perfectClosure K A))

local notation "F" => fixedField H.toSubgroup
local notation "D" => imageFixedField ψ H
local notation "V" => U.comap (algebraMap F A)
local notation "T" => W.comap (algebraMap D B)

include k l in
/-- At finite residues the specialization is induced by a unique isomorphism of
the actual multiplicative groups of the residue fields. -/
theorem existsUnique_residueUnits_onPerfections
    [Finite (ResidueField (U.comap (algebraMap K A)))]
    [Finite (ResidueField (W.comap (algebraMap L B)))]
    (hD : ∀ g, g ∈ U.decompositionSubgroup K ↔ φ g ∈ W.decompositionSubgroup L)
    (hI : ∀ g, g ∈ U.inertiaSubgroupIn K ↔ φ g ∈ W.inertiaSubgroupIn L)
    (c : Coefficients ψ) :
    let : IsAlgClosed A := IsAlgClosure.isAlgClosed K
    let : IsAlgClosed B := IsAlgClosure.isAlgClosed L
    let _ := closure_perfection K A
    let _ := closure_perfection L B
    ∃! f : (ResidueField T)ˣ ≃* (ResidueField V)ˣ,
      ∀ n : ℕ, [NeZero n] → Specializes T V n (c.transport H n) (Classes.congr n f) := by
  intro closedA closedB perfA perfB
  obtain ⟨p, hp, hK, hL⟩ := common_prime_of_iso k l φ
  have := finite_residue_fixedField (U := U) p H
  have : Finite (ResidueField T) := finite_residue_fixedField (U := W) p (target ψ H)
  obtain ⟨r, ⟨hs, hr⟩, -⟩ := existsUnique_specialization_onPerfections k l hD hI H c
  exact existsUnique_finite_specialization (c.transport H) r
    (fun n _ ↦ (map_unitClasses_onPerfections k l hI H n c).le) hs hr

end Nyll.NeukirchUchida.Positive

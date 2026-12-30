/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.Rank.GeometricResidues

/-! # Simultaneous translates by all algebraic constants -/

public section

namespace Nyll.NeukirchUchida.Positive

open IsLocalRing IntermediateField

variable {A Θ : Type*} [Field A] [Field Θ]

/-- A ratio of integral units is a unit and its residue is the
quotient of the residues, also after transport to another field. -/
theorem reduced_unit_ratio {U : ValuationSubring A} (e : ResidueField U ≃+* Θ)
    (a b : U) (ha : e (residue U a) ≠ 0) (hb : e (residue U b) ≠ 0) :
    ∃ h : (a : A) / (b : A) ∈ U, IsUnit (⟨_, h⟩ : U) ∧
      e (residue U ⟨_, h⟩) = e (residue U a) / e (residue U b) := by
  have hu := (residue_ne_zero_iff_isUnit _).mp ((map_ne_zero e).mp hb)
  let v := a * (hu.unit⁻¹ : Uˣ).val
  have he : v * b = a := by
    change a * (hu.unit⁻¹ : Uˣ).val * hu.unit.val = a
    rw [mul_assoc, hu.unit.inv_mul, mul_one]
  have hc : (b : A) ≠ 0 := fun h ↦ hu.ne_zero (Subtype.ext h)
  have hv : (v : A) = (a : A) / (b : A) :=
    (eq_div_iff hc).mpr (congrArg U.subtype he)
  have hv' : e (residue U v) = e (residue U a) / e (residue U b) := by
    apply (eq_div_iff hb).mpr
    rw [← map_mul, ← map_mul, he]
  have h : (a : A) / (b : A) ∈ U := hv ▸ v.property
  refine ⟨h, ?_⟩
  rw [show (⟨_, h⟩ : U) = v from Subtype.ext hv.symm]
  exact ⟨(residue_ne_zero_iff_isUnit _).mp ((map_ne_zero e).mp
    (hv'.symm ▸ div_ne_zero ha hb)), hv'⟩

variable {k : Type*} [Field k] [Finite k] [Algebra k A]
    (U : ValuationSubring A) (e : ResidueField U ≃+* Θ)
    (F : Type*) [Field F] [Algebra F Θ]

local notation "C" => algebraicClosure k A
local notation "D" => algebraicClosure F Θ

/-- Constants in the source are transported into the relative
constants of the target via the residue isomorphism. -/
noncomputable def translateConstants : C →+* D :=
  let i := e.toRingHom.comp (constantReduction k U)
  i.codRestrict D (map_constant_mem k F i)

variable (a : U)

/-- A nonconstant residue stays nonzero under every translate. -/
theorem translate_ne (ht : Transcendental D (e (residue U a))) (c : C) :
    e (residue U (a - ⟨(c : A), integral_constant k U c⟩)) ≠ 0 := by
  rw [map_sub, map_sub]
  intro h
  apply ht
  rw [sub_eq_zero.mp h]
  exact isAlgebraic_algebraMap (A := Θ) (translateConstants U e F c)

/-- Two translates have a well-defined quotient in the valuation
ring, with the prescribed ratio as transported residue. -/
theorem translate_ratio (ht : Transcendental D (e (residue U a))) (c b : C) :
    ∃ h : ((a : A) - (c : A)) / ((a : A) - (b : A)) ∈ U, IsUnit (⟨_, h⟩ : U) ∧
      e (residue U ⟨_, h⟩) =
        (e (residue U a) - (translateConstants U e F c : Θ)) /
        (e (residue U a) - (translateConstants U e F b : Θ)) := by
  obtain ⟨h, hu, he⟩ := reduced_unit_ratio e _ _ (translate_ne U e F a ht c)
    (translate_ne U e F a ht b)
  refine ⟨h, hu, ?_⟩
  rw [map_sub, map_sub, map_sub, map_sub] at he
  exact he

end Nyll.NeukirchUchida.Positive

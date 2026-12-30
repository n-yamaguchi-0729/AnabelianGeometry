/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Horizontal.Conjugates
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.Valuation.LocalSubring

/-! # Transitivity on prolongations of an arbitrary valuation in a Galois extension -/

public section

namespace Nyll.NeukirchUchida.Horizontal

open IsLocalRing
open scoped Pointwise

variable {K A : Type*} [Field K] [Field A] [Algebra K A] {U V : ValuationSubring A}

/-- Restriction forgets the conjugation of a prolongation. -/
theorem restrict_smul (g : Gal(A/K)) (U : ValuationSubring A) :
    (g • U).comap (algebraMap K A) = U.comap (algebraMap K A) := by
  apply SetLike.ext
  intro x
  rw [ValuationSubring.mem_comap, ValuationSubring.mem_comap]
  have h : g (algebraMap K A x) ∈ g • U ↔ algebraMap K A x ∈ U :=
    ValuationSubring.smul_mem_pointwise_smul_iff
  rwa [g.commutes] at h

local notation "O" => U.comap (algebraMap K A)
local notation "R" => integralConjugates K U

variable [IsGalois K A]

private theorem other_mem (he : U.comap (algebraMap K A) = V.comap (algebraMap K A))
    (a : R) : (a : A) ∈ V := by
  let f := ((algebraMap K A).comp (O).subtype).codRestrict V (fun x ↦
    show (x : K) ∈ V.comap (algebraMap K A) from he ▸ x.property)
  have hi : IsIntegral V (a : A) :=
    IsIntegral.map_of_comp_eq f (R).subtype rfl (Algebra.IsIntegral.isIntegral a)
  obtain ⟨b, hb⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral hi
  exact hb ▸ b.property

/-- Galois conjugacy of prolongations, also for non-discrete valuations
and infinite Galois extensions. -/
theorem prolong_orbit (he : U.comap (algebraMap K A) = V.comap (algebraMap K A)) :
    ∃ g : Gal(A/K), g • U = V := by
  let : TopologicalSpace R := ⊥
  have : DiscreteTopology R := ⟨rfl⟩
  let f : R →+* V := (R).subtype.codRestrict V (other_mem he)
  let a := reduceConjugates K U
  let b := (residue V).comp f
  have h : (RingHom.ker a).under O = (RingHom.ker b).under O := by
    apply Ideal.ext
    intro x
    change residue U (atPlace K U (algebraMap (O) (R) x)) = 0 ↔
      residue V (f (algebraMap (O) (R) x)) = 0
    rw [residue_eq_zero_iff, residue_eq_zero_iff, ← U.coe_mem_nonunits_iff,
      ← V.coe_mem_nonunits_iff]
    change algebraMap K A (x : K) ∈ U.nonunits ↔ algebraMap K A (x : K) ∈ V.nonunits
    rw [U.mem_nonunits_iff_or, V.mem_nonunits_iff_or, ← map_inv₀]
    exact or_congr Iff.rfl (not_congr (SetLike.ext_iff.mp he _))
  have := RingHom.ker_isPrime a
  have := RingHom.ker_isPrime b
  obtain ⟨g, hg⟩ := Algebra.IsInvariant.exists_smul_of_under_eq_of_profinite
    (G := Gal(A/K)) _ _ h
  refine ⟨g, ValuationSubring.eq_of_le_of_comap_eq (K := K) ?_ ((restrict_smul g U).trans he)⟩
  intro x hx
  obtain ⟨y, rfl⟩ := g.surjective x
  have hy : y ∈ U := ValuationSubring.smul_mem_pointwise_smul_iff.mp hx
  obtain ⟨c, d, hd, hc⟩ := clear_conjugates K U ⟨y, hy⟩
  have hd' : residue V (f (g • d)) ≠ 0 := by
    change g • d ∉ RingHom.ker b
    rw [hg, Ideal.smul_mem_pointwise_smul_iff]
    exact hd
  have e : V.valuation (g (d : A)) = 1 := (V.valuation_eq_one_iff (f (g • d))).mp
    ((residue_ne_zero_iff_isUnit _).mp hd')
  have hm : (g (d : A))⁻¹ ∈ V := by
    rw [← V.valuation_le_one_iff, map_inv₀, e, inv_one]
  have he' : (c : A) = (d : A) * y := congrArg Subtype.val hc
  have hd₀ : g (d : A) ≠ 0 := V.valuation.ne_zero_iff.mp
    (e.trans_ne one_ne_zero)
  have hw : g (c : A) * (g (d : A))⁻¹ ∈ V := V.mul_mem _ _ (other_mem he (g • c)) hm
  rwa [he', map_mul, mul_comm (g (d : A)), mul_inv_cancel_right₀ hd₀] at hw

end Nyll.NeukirchUchida.Horizontal

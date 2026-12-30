/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.Rank.DivisorEquivalence
public import Nyll.NeukirchUchida.Positive.Rank.DivisorConjugation
public import Nyll.NeukirchUchida.Positive.OpenField

/-! # Exact recognition of the Galois action by its divisors -/

public section

namespace Nyll.NeukirchUchida.Positive

open scoped Pointwise

variable {K L A B : Type*} [Field K] [Field L] [Field A] [Field B]
    [Algebra K A] [Algebra L B] [IsAlgClosure K A] [IsAlgClosure L B]
    [Infinite K] [Infinite L]
    (k l : Type*) [Field k] [Field l] [Finite k] [Finite l] [Algebra k K] [Algebra l L]
    [Algebra.EssFiniteType k K] [Algebra.EssFiniteType l L]
    (φ : Gal(A/K) ≃ₜ* Gal(B/L)) (e : B ≃+* A)

local notation "Divs" k:max F:max E:max =>
  {U : ValuationSubring E // IsDivisorial k (U.comap (algebraMap F E))}

/-- Transport of the divisors characterizes the realization of
the given group isomorphism. The field isomorphism need not a priori
preserve the ground fields, their perfections or any finite levels. -/
theorem realization_iff_divisors :
    (∀ (g : Gal(A/K)) (b : B), φ g b = e.symm (g (e b))) ↔
      ∀ u : Divs k K A, (divisorialEquiv k l φ u).val = u.val.comap e.toRingHom := by
  constructor
  · intro h u
    refine (unique_divisor_image k l φ u.property).unique
      ⟨(divisorialEquiv k l φ u).property.coatom, divisorialEquiv_decomposition k l φ u⟩
      ⟨((pullbackOrder e).isCoatom_iff _).mpr u.property.coatom, fun g ↦ ?_⟩
    exact pullback_decomposition e _ g (φ g) (h g)
  intro h
  obtain ⟨H, hH⟩ := exists_open_fixes_image (K := K) l
    (e.toRingHom.comp (algebraMap L B))
  obtain ⟨p, hp, hK, _⟩ := common_prime_of_iso k l φ
  have : CharP k p := (algebraMap k K).charP (algebraMap k K).injective p
  apply realization_of_open (k := k) (p := p) φ e H
  intro g hg
  let t : Gal(B/L) := AlgEquiv.ofCommutes (e.trans (g.toRingEquiv.trans e.symm))
    fun c ↦ e.symm_apply_eq.mpr (hH g hg c)
  suffices ht : φ g * t⁻¹ = 1 by
    rw [mul_inv_eq_one.mp ht]
    exact fun _ ↦ rfl
  apply eq_one_of_fixes_divisors l
  intro W hW
  obtain ⟨u, hu⟩ := (divisorialEquiv k l φ).surjective ⟨W, hW⟩
  let v : Divs k K A := ⟨g⁻¹ • u.val, by rw [Horizontal.restrict_smul]; exact u.property⟩
  have hv : v.val.comap e.toRingHom = (φ g)⁻¹ • W := by
    rw [← h v, divisorialEquiv_smul k l φ u v g⁻¹ rfl, map_inv, hu]
  change (φ g * t⁻¹) • W = W
  have hw : W = u.val.comap e.toRingHom := (congrArg Subtype.val hu).symm.trans (h u)
  refine (mul_smul (φ g) t⁻¹ W).trans ?_
  have ht : t⁻¹ • W = (φ g)⁻¹ • W := by
    rw [← hv, hw, show v.val = g⁻¹ • u.val from rfl,
      pullback_inv_smul e u.val g t (fun _ ↦ rfl)]
  exact (congrArg (φ g • ·) ht).trans (smul_inv_smul (φ g) W)

end Nyll.NeukirchUchida.Positive

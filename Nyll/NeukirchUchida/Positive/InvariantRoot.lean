/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.Eigenvector
public import Nyll.NeukirchUchida.Conjugation
public import Nyll.GaloisCohomology.Topology.GaloisRestrictionScalars

/-! # Kummer witnesses for an invariant character -/

public section

namespace Nyll.NeukirchUchida.Positive

open KummerTheory Nyll.NeukirchUchida.Cyclotomic

variable {K S : Type*} [Field K] [Field S] [Algebra K S]
    {E : IntermediateField K S} {H : OpenSubgroup Gal(S/K)} {n a : ℕ} {ζ : Sˣ}

private theorem character_conj {d : H → ZMod n} (hd : ∀ g h, d (g * h) = d g + d h)
    (g h : H) : d (h⁻¹ * g * h) = d g := by
  have ho := hd 1 1
  rw [one_mul] at ho
  have h0 : d 1 = 0 := add_left_cancel (ho.symm.trans (add_zero _).symm)
  rw [hd, hd, add_comm (d h⁻¹), add_assoc, ← hd, inv_mul_cancel, h0, add_zero]

/-- If a character extends to an automorphism of the pair, the
transformed Kummer class is its cyclotomic power. -/
theorem fixed_quotient_of_character (hζ : IsPrimitiveRoot ζ n)
    {d : H → ZMod n} (hd : ∀ g h, d (g * h) = d g + d h)
    (hi : ∀ g : Gal(S/E), g.restrictScalars K ∈ H)
    {z : S}
    (he : ∀ g : Gal(S/E), g z =
      (primitiveRootCoordinate hζ (d ⟨g.restrictScalars K, hi g⟩) : S) * z)
    {σ : Gal(S/K)} (hσ : σ ∈ H) (e : Gal(E/K)) (h : ∀ x : E, (e x : S) = σ x)
    (ha : ∀ y : S, y ^ n = 1 → σ y = y ^ a) (g : Gal(S/E)) :
    g (σ z / z ^ a) = σ z / z ^ a := by
  let j := conjugation e.toRingEquiv σ.toRingEquiv (fun x ↦ (h x).symm) g
  let c := d ⟨g.restrictScalars K, hi g⟩
  let t : S := primitiveRootCoordinate hζ c
  have hj : j z = t * z := by
    have hh : d ⟨j.restrictScalars K, hi j⟩ = c :=
      character_conj hd ⟨g.restrictScalars K, hi g⟩ ⟨σ, hσ⟩
    rw [he, hh]
  have ht : t ^ n = 1 := by
    unfold t
    rw [← Units.val_pow_eq_pow_val, primitiveRootCoordinate_pow_eq_one, Units.val_one]
  have ht' : t ≠ 0 := Units.ne_zero _
  have hg : g (σ z) = t ^ a * σ z := by
    have h' : σ.symm (g (σ z)) = t * z := hj
    rw [σ.symm_apply_eq, map_mul, ha t ht] at h'
    exact h'
  have hz' : g z = t * z := he g
  rw [map_div₀, map_pow, hg, hz', mul_pow, mul_div_mul_left _ _ (pow_ne_zero _ ht')]

end Nyll.NeukirchUchida.Positive

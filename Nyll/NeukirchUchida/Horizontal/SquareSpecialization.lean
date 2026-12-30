/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Horizontal.BaseSquares
public import Nyll.NeukirchUchida.Horizontal.ResidueKummer

/-! # Reduction of matching square classes along divisors -/

public section

namespace Nyll.NeukirchUchida.Horizontal

open IsLocalRing

variable {K L A B : Type*} [Field K] [Field L] [Field A] [Field B]
    [Algebra K A] [Algebra L B] {φ : Gal(A/K) ≃ₜ* Gal(B/L)}
    {U : ValuationSubring A} {W : ValuationSubring B} {d : ℕ}

private theorem reduce_sign (e : ResidueField W ≃+* ResidueField U)
    (χ : rootsOfUnity 2 B ≃* rootsOfUnity 2 A) (ζ : rootsOfUnity 2 B) :
    e (residue W (integralRoot W ζ)) = residue U (integralRoot U (χ ζ)) := by
  by_cases he : ζ = 1
  · have hb : integralRoot W ζ = 1 := Subtype.ext (by rw [he]; rfl)
    have ha : integralRoot U (χ ζ) = 1 := Subtype.ext (by rw [he, map_one]; rfl)
    rw [ha, hb, map_one, map_one, map_one]
  have hn : χ ζ ≠ 1 := fun h ↦ he (χ.injective (h.trans (map_one χ).symm))
  have hb : integralRoot W ζ = -1 := Subtype.ext
    ((sq_eq_one_iff.mp ((mem_rootsOfUnity' _ _).mp ζ.property)).resolve_left
      (fun h ↦ he (rootsOfUnity.coe_injective h)))
  have ha : integralRoot U (χ ζ) = -1 := Subtype.ext
    ((sq_eq_one_iff.mp ((mem_rootsOfUnity' _ _).mp (χ ζ).property)).resolve_left
      (fun h ↦ hn (rootsOfUnity.coe_injective h)))
  rw [ha, hb, map_neg, map_one, map_neg, map_one, map_neg, map_one]

variable [IsGalois K A]

local notation "V" => U.comap (algebraMap K A)

/-- Matching ground-field square classes reduce to the same square class
under the reconstructed map of base residue fields. -/
theorem DivisorMatch.reduce_pair (p : DivisorMatch φ U d)
    {χ : rootsOfUnity 2 B ≃* rootsOfUnity 2 A} {x : Kˣ} {y : Lˣ} (h : SquarePair φ χ x y)
    (a : V) (b : p.W.comap (algebraMap L B)) (ha : (a : K) = x) (hb : (b : L) = y) :
    ∃ z, z ^ 2 = residue _ b / p.base.symm (residue _ a) := by
  have := p.char
  have : CharZero (ResidueField V) := charZero_of_injective_ringHom p.base.toRingHom.injective
  obtain ⟨u, v, hu, hv, hp⟩ := h
  rw [← ha] at hv
  rw [← hb] at hu
  obtain ⟨t, ht⟩ := residue_quotient_pow U p.W (K := K) (L := L) p.decomp.equiv
    p.e.toRingHom p.action p.base.toRingHom p.commutes χ (reduce_sign p.e χ)
    b a hu hv (fun g ↦ hp g.val (Subgroup.mem_top _))
  refine ⟨p.base.symm t, ?_⟩
  change t ^ 2 = p.base (residue _ b) / residue _ a at ht
  rw [← map_pow, ht, map_div₀, p.base.symm_apply_apply]

end Nyll.NeukirchUchida.Horizontal

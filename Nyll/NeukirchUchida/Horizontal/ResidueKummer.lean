/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Horizontal.ResidueQuotient
public import Mathlib.RingTheory.RootsOfUnity.Basic

/-!
# Descent of a quotient of radicals

An equivariant comparison on extended residue fields sends two radicals
with matching Kummer multipliers to a pair whose quotient descends to the
residue field of the original valuation.
-/

@[expose] public section

noncomputable section

namespace Nyll.NeukirchUchida.Horizontal

open IsLocalRing

variable {K L A B : Type*} [Field K] [Field L] [Field A] [Field B]
    [Algebra K A] [Algebra L B] (U : ValuationSubring A) (W : ValuationSubring B)
    {n : ℕ} [NeZero n]

/-- An integral power forces integrality of its radical. -/
theorem mem_of_pow_mem {x : A} (h : x ^ n ∈ U) : x ∈ U := by
  rw [← U.valuation_le_one_iff, map_pow, pow_le_one_iff_of_nonneg zero_le (NeZero.ne n)] at h
  exact (U.valuation_le_one_iff _).mp h

/-- A root of unity as an element of the valuation ring. -/
def integralRoot (ζ : rootsOfUnity n A) : U :=
  ⟨ζ.val.val, mem_of_pow_mem U (n := n)
    (by rw [(mem_rootsOfUnity' _ _).mp ζ.property]; exact U.one_mem)⟩

/-- A root of unity stays nonzero after reduction. -/
theorem residue_integralRoot_ne_zero (ζ : rootsOfUnity n A) :
    residue U (integralRoot U ζ) ≠ 0 := by
  rw [residue_ne_zero_iff_isUnit, U.valuation_eq_one_iff,
    ← pow_eq_one_iff_of_nonneg zero_le (NeZero.ne n), ← map_pow]
  exact (congrArg U.valuation ((mem_rootsOfUnity' _ _).mp ζ.property)).trans (map_one _)

local notation "V" => U.comap (algebraMap K A)
local notation "T" => W.comap (algebraMap L B)

variable [IsGalois K A] [CharZero (ResidueField (U.comap (algebraMap K A)))]

/-- Matching action on radicals forces the quotient of the reduced radicands
to be an `n`-th power in the original residue field. -/
theorem residue_quotient_pow
    (δ : U.decompositionSubgroup K → W.decompositionSubgroup L)
    (e : ResidueField W →+* ResidueField U)
    (he : ∀ g x, e (residueAction L W (δ g) x) = residueAction K U g (e x))
    (τ : ResidueField T →+* ResidueField V)
    (hτ : ∀ x, e (algebraMap (ResidueField T) (ResidueField W) x) =
      algebraMap (ResidueField V) (ResidueField U) (τ x))
    (χ : rootsOfUnity n B ≃* rootsOfUnity n A)
    (hχ : ∀ ζ, e (residue W (integralRoot W ζ)) = residue U (integralRoot U (χ ζ)))
    (a : T) (b : V) {u : B} {v : A}
    (hu : u ^ n = algebraMap L B (a : L)) (hv : v ^ n = algebraMap K A (b : K))
    (hp : ∀ g, ∃ ζ : rootsOfUnity n B,
      (δ g).val u = ζ.val.val * u ∧ g.val v = (χ ζ).val.val * v) :
    ∃ z : ResidueField V, z ^ n = τ (residue T a) / residue V b := by
  have := normal_residueField K U
  have : IsGalois (ResidueField V) (ResidueField U) := IsGalois.mk
  let x : W := ⟨u, mem_of_pow_mem W (n := n) (hu.symm ▸ a.property)⟩
  let y : U := ⟨v, mem_of_pow_mem U (n := n) (hv.symm ▸ b.property)⟩
  let z := e (residue W x) / residue U y
  have hfix (σ : Gal(ResidueField U / ResidueField V)) : σ z = z := by
    obtain ⟨g, rfl⟩ := residueAction_surjective K U σ
    obtain ⟨ζ, h₁, h₂⟩ := hp g
    have hx : δ g • x = integralRoot W ζ * x := Subtype.ext h₁
    have hy : g • y = integralRoot U (χ ζ) * y := Subtype.ext h₂
    unfold z
    rw [map_div₀, ← he, residueAction_apply, residueAction_apply, hx, hy,
      map_mul, map_mul, map_mul, hχ, mul_div_mul_left _ _ (residue_integralRoot_ne_zero _ _)]
  obtain ⟨w, hw⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed _).mpr hfix
  refine ⟨w, (algebraMap (ResidueField V) (ResidueField U)).injective ?_⟩
  have hx : x ^ n = W.comapHom _ a := Subtype.ext hu
  have hy : y ^ n = U.comapHom _ b := Subtype.ext hv
  rw [map_pow, hw, map_div₀, ← hτ, residue_algebraMap, residue_algebraMap]
  unfold z
  rw [div_pow, ← map_pow, ← map_pow, ← map_pow, hx, hy]

end Nyll.NeukirchUchida.Horizontal

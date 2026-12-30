/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.Rank.ResidueGroups
public import Nyll.NeukirchUchida.Horizontal.ResidueKummer

/-! # Descent of a quotient of radicals to a residue perfection -/

public section

namespace Nyll.NeukirchUchida.Positive

open IsLocalRing Horizontal
open scoped Horizontal

variable {K L A B : Type*} [Field K] [Field L] [Field A] [Field B]
    [Algebra K A] [Algebra L B] [IsAlgClosure L B]
    (p : ℕ) [Fact p.Prime] [CharP L p]
    {U : ValuationSubring A} {W : ValuationSubring B} {n r : ℕ} [NeZero n]

include p in
/-- For matching radicals the quotient of the specialized radicands is a power
in the perfection of the residue field. The exponent adjusting the second
radicand is determined solely by the action on the roots of unity. -/
theorem residue_quotient_in_perfection (e : ResidueField U ≃+* ResidueField W)
    (χ : rootsOfUnity n B ≃* rootsOfUnity n A)
    (hr : ∀ ζ, e (residue U (integralRoot U (χ ζ))) = residue W (integralRoot W ζ) ^ r)
    (a : W) (b : U) {u : B} {v : A} (hu : u ^ n = (a : B)) (hv : v ^ n = (b : A))
    (hp : ∀ t : W.decompositionSubgroup L, ∃ s : U.decompositionSubgroup K,
      (∀ x, e (residueAction K U s x) = residueAction L W t (e x)) ∧
      ∃ ζ : rootsOfUnity n B, t.val u = ζ.val.val * u ∧ s.val v = (χ ζ).val.val * v) :
    ∃ z : ResidueField W,
      z ∈ perfectClosure (ResidueField (W.comap (algebraMap L B))) (ResidueField W) ∧
      z ^ n = e (residue U b) / (residue W a) ^ r := by
  let x : W := ⟨u, mem_of_pow_mem W (n := n) (hu.symm ▸ a.property)⟩
  let y : U := ⟨v, mem_of_pow_mem U (n := n) (hv.symm ▸ b.property)⟩
  let z := e (residue U y) / (residue W x) ^ r
  have := (residue_perfection_galois L W p).1
  refine ⟨z, (mem_perfection_iff_fixed z).mpr ?_, ?_⟩
  · intro σ
    obtain ⟨t, rfl⟩ := absolute_residue_surjective L B W p σ
    obtain ⟨s, he, ζ, h₁, h₂⟩ := hp t
    have hx : t • x = integralRoot W ζ * x := Subtype.ext h₁
    have hy : s • y = integralRoot U (χ ζ) * y := Subtype.ext h₂
    unfold z
    rw [map_div₀, ← he, map_pow, residueAction_apply, residueAction_apply, hx, hy,
      map_mul, map_mul, map_mul, hr, mul_pow, mul_div_mul_left _ _
        (pow_ne_zero _ (residue_integralRoot_ne_zero _ _))]
  · have hx : x ^ n = a := Subtype.ext hu
    have hy : y ^ n = b := Subtype.ext hv
    unfold z
    rw [div_pow, pow_right_comm (residue W x) r n, ← map_pow, ← map_pow, ← map_pow, hx, hy]

end Nyll.NeukirchUchida.Positive

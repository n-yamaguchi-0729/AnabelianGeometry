/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.Curve.RayFrobenius
public import Nyll.GaloisCohomology.ProfiniteIntegers.ProfiniteInteger

/-! # Recovering the full constants and normalized arithmetic degree -/

public section

namespace Nyll.NeukirchUchida.Positive

open AlgebraicCurve LocalClassFieldTheory FunctionField FunctionField.RayClass
open ClassFormation

private theorem cancel_powers {X : Type*} {f g : X → ZHatMul}
    (hf : Function.Surjective f) (hg : Function.Surjective g)
    {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (h : ∀ x, f x ^ a = g x ^ b) :
    a = b ∧ ∀ x, g x = f x := by
  have he : (zHatMulNat a).toAddMonoidHom.range = (zHatMulNat b).toAddMonoidHom.range := by
    apply AddSubgroup.ext
    intro z
    constructor
    · rintro ⟨t, ht⟩
      obtain ⟨x, hx⟩ := hf (Multiplicative.ofAdd t)
      refine ⟨(g x).toAdd, ?_⟩
      have hx' := h x
      rw [hx] at hx'
      exact (congrArg Multiplicative.toAdd hx').symm.trans ht
    · rintro ⟨t, ht⟩
      obtain ⟨x, hx⟩ := hg (Multiplicative.ofAdd t)
      refine ⟨(f x).toAdd, ?_⟩
      have hx' := h x
      rw [hx] at hx'
      exact (congrArg Multiplicative.toAdd hx').trans ht
  have hab : a = b := by
    rw [← zHatMulNat_range_index a ha, ← zHatMulNat_range_index b hb, he]
  subst b
  refine ⟨rfl, fun x ↦ ?_⟩
  apply Multiplicative.ext
  exact zHatMulNat_injective ha (congrArg Multiplicative.toAdd (h x).symm)

private theorem constant_size (k K : Type*) [Field k] [Finite k] [Field K] [Algebra k K]
    [Algebra (RatFunc k) K] [IsScalarTower k (RatFunc k) K] [FunctionField k K]
    (p : ℕ) [Fact p.Prime] [CharP K p] :
    ∃ a : ℕ, 0 < a ∧ Nat.card (algebraicClosure k K) = p ^ a := by
  let C := algebraicClosure k K
  have : Algebra.EssFiniteType k K := essFiniteType k K
  have : Finite C := FieldTheory.finite_algebraicClosure_of_finite_base k K
  have : CharP C p := (algebraMap C K).charP (algebraMap C K).injective p
  let := Fintype.ofFinite C
  obtain ⟨a, _, h⟩ := FiniteField.card C p
  exact ⟨a, a.property, Nat.card_eq_fintype_card.trans h⟩

variable {K L A B : Type*} [Field K] [Field L] [Field A] [Field B]
    [Algebra K A] [Algebra L B] [IsAlgClosure K A] [IsAlgClosure L B]
    (k l : Type*) [Field k] [Field l] [Finite k] [Finite l]
    [Algebra k K] [Algebra l L] [Algebra (RatFunc k) K] [Algebra (RatFunc l) L]
    [IsScalarTower k (RatFunc k) K] [IsScalarTower l (RatFunc l) L]
    [FunctionField k K] [FunctionField l L]
    [HasPrincipalDivisors k K] [HasPrincipalDivisors l L]
    (φ : Gal(A/K) ≃ₜ* Gal(B/L))

variable (m : AlgebraicCurve.Modulus k K) (n : AlgebraicCurve.Modulus l L)
    (hm : ∀ v, m v ≤ 1) (hn : ∀ v, n (placeEquiv k l φ v) = m v)

local notation "γ" => curveRayEquiv k l φ m n hm hn

/-- The full constant fields have equal sizes, and the induced ray
isomorphism preserves normalized degree. No common choice of coefficient
field or compatibility of arithmetic markings is assumed. -/
theorem curveRayEquiv_degree :
    Nat.card (algebraicClosure k K) = Nat.card (algebraicClosure l L) ∧
    ∀ x, rayAbelianDegree n (γ x) = rayAbelianDegree m x := by
  obtain ⟨p, hp, hK, hL⟩ := curve_characteristic k l φ
  obtain ⟨a, ha, hca⟩ := constant_size k K p
  obtain ⟨b, hb, hcb⟩ := constant_size l L p
  let power (i : ℕ) : ZHatMul →ₜ* ZHatMul := ⟨powMonoidHom i, continuous_id.pow _⟩
  let d₁ : localAbsoluteAbelianProfinite K ⧸ artinRaySubgroup m →ₜ* ZHatMul :=
    ⟨rayAbelianDegree m, continuous_rayAbelianDegree m⟩
  let d₂ : localAbsoluteAbelianProfinite L ⧸ artinRaySubgroup n →ₜ* ZHatMul :=
    ⟨rayAbelianDegree n, continuous_rayAbelianDegree n⟩
  have hpow : (power a).comp d₁ = (power b).comp (d₂.comp (γ).toContinuousMonoidHom) := by
    apply rayAbelianHom_ext_arithmeticFrobenius m
    intro v hv
    change rayAbelianDegree m (arithmeticRayFrobenius m v hv) ^ a =
      rayAbelianDegree n (γ (arithmeticRayFrobenius m v hv)) ^ b
    rw [curveRayEquiv_frobenius, rayAbelianDegree_arithmeticRayFrobenius,
      rayAbelianDegree_arithmeticRayFrobenius]
    let d := (v.extendConstants (algebraicClosure k K)).deg
    let e := ((placeEquiv k l φ v).extendConstants (algebraicClosure l L)).deg
    have hde : a * d = b * e := by
      apply Nat.pow_right_injective hp.out.one_lt
      dsimp only [d, e]
      rw [pow_mul, pow_mul, ← hca, ← hcb, fullConstant_norm, fullConstant_norm,
        placeEquiv_card k l φ v]
    apply Multiplicative.ext
    change a • (d : ZHat) = b • (e : ZHat)
    rw [nsmul_eq_mul, nsmul_eq_mul, ← Nat.cast_mul, ← Nat.cast_mul, hde]
  have hs : Function.Surjective (rayAbelianDegree m) := by
    intro z
    obtain ⟨x, hx⟩ := absoluteAbelianDegree_surjective k K z
    exact ⟨QuotientGroup.mk' (artinRaySubgroup m) x, hx⟩
  have ht : Function.Surjective fun x ↦ rayAbelianDegree n (γ x) := by
    intro z
    obtain ⟨x, hx⟩ := absoluteAbelianDegree_surjective l L z
    obtain ⟨y, hy⟩ := (γ).surjective (QuotientGroup.mk' (artinRaySubgroup n) x)
    exact ⟨y, (congrArg (rayAbelianDegree n) hy).trans hx⟩
  obtain ⟨hab, h⟩ := cancel_powers hs ht ha hb (fun x ↦ DFunLike.congr_fun hpow x)
  exact ⟨hca.trans ((congrArg (fun i ↦ p ^ i) hab).trans hcb.symm), h⟩

end Nyll.NeukirchUchida.Positive

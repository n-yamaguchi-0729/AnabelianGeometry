/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.Uniqueness
public import Nyll.NeukirchUchida.Positive.Curve.PlacesEquiv

/-! # Removing the Frobenius ambiguity for maps of the original fields -/

public section

namespace Nyll.NeukirchUchida.Positive

open AlgebraicCurve

private theorem order_dvd {K L : Type*} [Field K] [Field L] {k : Type*} [Field k] [Algebra k K]
    (v : Place k K) (f g : L ≃+* K) {a b : ℕ} (h : ∀ y, f y ^ a = g y ^ b) :
    b ∣ a := by
  obtain ⟨x, hx⟩ := v.exists_ord_eq_one
  obtain ⟨y, rfl⟩ := f.surjective x
  have he := congrArg v.ord (h y)
  rw [← zpow_natCast, ← zpow_natCast, v.ord_zpow, v.ord_zpow, hx, mul_one] at he
  exact Int.natCast_dvd_natCast.mp ⟨_, he⟩

variable {K L A B : Type*} [Field K] [Field L] [Field A] [Field B]
    [Algebra K A] [Algebra L B] [IsAlgClosure K A] [IsAlgClosure L B]
    (k : Type*) [Field k] [Finite k] [Algebra k K]
    [Algebra (RatFunc k) K] [IsScalarTower k (RatFunc k) K] [FunctionField k K]

include k in
omit [IsAlgClosure L B] in
/-- For a one-variable function field, the requirement of mapping the
original fields onto each other removes all Frobenius ambiguity. -/
theorem pointed_unique (φ : Gal(A/K) ≃ₜ* Gal(B/L)) {e f : B ≃+* A}
    (he : ∃ τ : L ≃+* K, ∀ x, e (algebraMap L B x) = algebraMap K A (τ x))
    (hf : ∃ υ : L ≃+* K, ∀ x, f (algebraMap L B x) = algebraMap K A (υ x))
    (hge : ∀ g x, φ g x = e.symm (g (e x))) (hgf : ∀ g x, φ g x = f.symm (g (f x))) :
    e = f := by
  obtain ⟨τ, hτ⟩ := he
  obtain ⟨υ, hυ⟩ := hf
  obtain ⟨p, hp, hK, _⟩ := curve_characteristic k k (ContinuousMulEquiv.refl Gal(A/K))
  have : CharP k p := (algebraMap k K).charP (algebraMap k K).injective p
  have : CharP A p := charP_of_injective_ringHom (algebraMap K A).injective p
  have : Algebra.EssFiniteType k K := FunctionField.essFiniteType k K
  have : Infinite (RatFunc k) := Infinite.of_injective _ (RatFunc.algebraMap_injective k)
  have : Infinite K := Infinite.of_injective _ (algebraMap (RatFunc k) K).injective
  obtain ⟨i, j, hij⟩ :=
    (realization_iff_frobenius (k := k) (p := p) (f := f) φ hge).mp hgf
  have h (y : L) : τ y ^ p ^ i = υ y ^ p ^ j := by
    apply (algebraMap K A).injective
    rw [map_pow, map_pow, ← hτ, ← hυ, hij]
  obtain ⟨v⟩ := FunctionField.nonempty_place k K
  have heq : p ^ i = p ^ j :=
    Nat.dvd_antisymm (order_dvd v υ τ fun y ↦ (h y).symm) (order_dvd v τ υ h)
  apply RingEquiv.ext
  intro y
  apply iterateFrobenius_inj A p i
  rw [iterateFrobenius_def, iterateFrobenius_def, hij, heq]

end Nyll.NeukirchUchida.Positive

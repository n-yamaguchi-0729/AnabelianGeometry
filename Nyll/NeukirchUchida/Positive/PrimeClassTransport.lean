/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.KummerMap.PureClasses
public import Nyll.NeukirchUchida.KummerMap.BaseEquiv
public import Nyll.NeukirchUchida.Positive.Criterion

/-! # Kummer transport over the original, possibly imperfect, fields -/

public section

namespace Nyll.NeukirchUchida

open KummerMap

/-- Form the ratio of two corresponding classes and change its representative
on the second side by an arbitrary power of the modulus. -/
theorem KummerMap.map_classOf_div_mul_pow {K L : Type*} [Field K] [Field L] {n : ℕ}
    {f : Classes n K ≃* Classes n L} {x x' : Kˣ} {y y' : Lˣ}
    (h : f (classOf n x) = classOf n y) (h' : f (classOf n x') = classOf n y')
    (b : Lˣ) : f (classOf n (x / x')) = classOf n (y / y' * b ^ n) := by
  have hb : classOf n (b ^ n) = 1 := (QuotientGroup.eq_one_iff _).mpr ⟨b, rfl⟩
  rw [map_div, map_div, h, h', map_mul, map_div, hb]
  exact (mul_one (classOf n y / classOf n y')).symm

namespace Positive

variable {K L A B : Type*} [Field K] [Field L] [Field A] [Field B]
    [Algebra K A] [Algebra L B] [IsAlgClosure K A] [IsAlgClosure L B]
    {φ : Gal(A/K) ≃ₜ* Gal(B/L)} {n : ℕ} {χ : rootsOfUnity n B ≃* rootsOfUnity n A}

/-- The Kummer relation between two ambient elements is unchanged when the
ground fields are replaced by their perfections. -/
theorem rel_perfection_iff (x : B) (y : A) :
    Rel (onPerfections φ) ⊤ χ x y ↔ Rel φ ⊤ χ x y := by
  constructor
  · rintro ⟨u, v, hu, hv, h⟩
    exact ⟨u, v, hu, hv, fun g _ ↦ h ((perfectionGalois K A).symm g) trivial⟩
  · rintro ⟨u, v, hu, hv, h⟩
    exact ⟨u, v, hu, hv, fun g _ ↦ h (g.restrictScalars K) trivial⟩

/-- An equivariant coefficient identification transports prime-to-characteristic
classes between the two ground fields without assuming either is perfect. -/
theorem exists_prime_transport {p : ℕ} [ExpChar K p] [ExpChar L p] [NeZero n]
    (hn : p.Coprime n) (hχ : Equivariant φ ⊤ χ) :
    ∃ f : Classes n K ≃* Classes n L, ∀ (x : Kˣ) (y : Lˣ),
      f (classOf n x) = classOf n y ↔ Rel φ ⊤ χ (algebraMap L B y) (algebraMap K A x) := by
  have : IsAlgClosed A := IsAlgClosure.isAlgClosed K
  have : IsAlgClosed B := IsAlgClosure.isAlgClosed L
  have := closure_perfection K A
  have := closure_perfection L B
  have he : Equivariant (onPerfections φ) ⊤ χ :=
    fun g _ ζ ↦ hχ (g.restrictScalars K) trivial ζ
  let i := pureEquiv K (perfectClosure K A) p hn
  let j := pureEquiv L (perfectClosure L B) p hn
  refine ⟨(i.trans he.baseEquiv.symm).trans j.symm, fun x y ↦ ?_⟩
  rw [MulEquiv.trans_apply, MulEquiv.symm_apply_eq, MulEquiv.trans_apply,
    MulEquiv.symm_apply_eq, eq_comm, ← rel_perfection_iff]
  exact he.baseEquiv_apply_iff
    (Units.map (algebraMap L (perfectClosure L B)).toMonoidHom y)
    (Units.map (algebraMap K (perfectClosure K A)).toMonoidHom x)

end Positive

end Nyll.NeukirchUchida

/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.GaloisCohomology.FieldTheory.PartialMonomialTests
public import Nyll.GaloisCohomology.FieldTheory.WeightedLinearTests
import Mathlib.Algebra.BigOperators.Group.Finset.Lemmas

/-! # Finite support for partial tests on a sequence -/

public section

namespace GaloisCohomology

universe v

variable (Ω : Type*) [Field Ω] (p : ℕ) {M : Type*} [AddCommGroup M] (a : ℕ → M)

private theorem test_of_product {ι : Type*} [Fintype ι] (g : ι → Ω ≃+* Ω)
    (u : ι → ℤ) (f : M →ₗ[ℤ] ℤ)
    (h : ∀ n, p.Coprime n → ∀ ζ : Ωˣ, ζ ^ n = 1 →
      ζ ^ f (a n) = ∏ i, Units.map (g i).toRingHom.toMonoidHom ζ ^ u i) :
    MonomialTest Ω p a f := by
  let w : Ωˣ →* Ωˣ := ∏ i, Units.map (g i).toRingHom.toMonoidHom ^ u i
  refine ⟨w, 1, ?_, one_ne_zero, fun n hn ζ hζ ↦ ?_⟩
  · exact Subgroup.prod_mem _ fun i _ ↦ (automorphismProducts Ω).zpow_mem
      (Subgroup.subset_closure ⟨g i, rfl⟩) _
  simp only [w, Nat.cast_one, one_mul, MonoidHom.finsetProd_apply, MonoidHom.zpow_apply,
    h n hn ζ hζ]

variable [hp : Fact p.Prime] [Algebra (ZMod p) Ω] [Infinite Ω]
    [Algebra.IsAlgebraic (ZMod p) Ω] [Module.Finite ℤ M]

open scoped Classical in
/-- All partial tests of a sequence have a common finite set of possible
Frobenius orbits. Each projection can be computed with an arbitrary
compatible normalization, independently of the original test. -/
theorem exists_supported_tests :
    ∃ S : Set (Ω ≃+* Ω), S.Finite ∧ ∀ e : Ω ≃+* Ω,
      ∃ (D : ℕ) (b : M), D ≠ 0 ∧ (b ≠ 0 → ∃ s ∈ S, SameFrobeniusOrbit p s e) ∧
      ∀ {ι : Type v} [Fintype ι] (g : ι → Ω ≃+* Ω) (m : ℕ) (r : ι → ℕ),
        (∀ i, SameFrobeniusOrbit p (g i) e → ∀ x, g i x ^ p ^ m = e x ^ p ^ r i) →
        ∀ (f : M →ₗ[ℤ] ℤ) (t : ι → ℤ),
          (∀ n : ℕ, p.Coprime n → ∀ ζ : Ωˣ, ζ ^ n = 1 →
            ζ ^ f (a n) = ∏ i, Units.map (g i).toRingHom.toMonoidHom ζ ^ t i) →
          f b * (p : ℤ) ^ m =
            (∑ i ∈ Finset.univ.filter (fun i ↦ SameFrobeniusOrbit p (g i) e),
              (p : ℤ) ^ r i * t i) * (D : ℤ) := by
  obtain ⟨d, l, v, h, hd, hv⟩ := exists_monomial_on_tests Ω p a
  refine ⟨Set.range h, Set.finite_range _, fun e ↦ ?_⟩
  obtain ⟨j, b, hb⟩ := exists_frobenius_orbit_vector p e h v
  let P := ∃ s ∈ Set.range h, SameFrobeniusOrbit p s e
  let c := if P then b else 0
  have hc (f : M →ₗ[ℤ] ℤ) (ζ : Ωˣ) :
      (∏ i : {i // SameFrobeniusOrbit p (h i) e},
        Units.map (h i).toRingHom.toMonoidHom ζ ^ f (v i)) ^ p ^ j =
          Units.map e.toRingHom.toMonoidHom ζ ^ f c := by
    by_cases ha : P
    · rw [show c = b from ite_eq_left ha]
      exact hb f ζ
    have : IsEmpty {i // SameFrobeniusOrbit p (h i) e} :=
      ⟨fun i ↦ ha ⟨_, ⟨i.val, rfl⟩, i.property⟩⟩
    rw [show c = 0 from ite_eq_right ha, map_zero, zpow_zero, Fintype.prod_empty, one_pow]
  refine ⟨d * p ^ j, c, mul_ne_zero hd (pow_ne_zero _ hp.out.ne_zero),
    fun hn ↦ Classical.byContradiction fun h' ↦ hn (ite_eq_right h'), ?_⟩
  intro ι _ g m r hr f t ht
  have hf := test_of_product Ω p a g t f ht
  have he (ζ : Ωˣ) :
      (∏ i, Units.map (h i).toRingHom.toMonoidHom ζ ^ f (v i)) =
        ∏ i, Units.map (g i).toRingHom.toMonoidHom ζ ^ (t i * (d : ℤ)) := by
    obtain ⟨n, hn, hζ⟩ := exists_prime_to_char_level Ω p ζ
    rw [← hv f hf n hn ζ hζ, zpow_mul', ht n hn ζ hζ, ← Finset.prod_zpow]
    exact Finset.prod_congr rfl fun i _ ↦ (zpow_mul _ _ _).symm
  apply unit_exponent_eq p e
  intro ζ
  have hζ := unit_prod_eq_on_frobenius_orbit p e h (fun i ↦ f (v i))
    g (fun i ↦ t i * (d : ℤ)) he ζ
  simp only [zpow_mul, Finset.prod_zpow] at hζ
  rw [zpow_natCast] at hζ
  rw [zpow_mul, ← Nat.cast_pow, zpow_natCast, ← hc f ζ, hζ,
    ← pow_mul _ d (p ^ j), pow_right_comm,
    frobenius_weighted_product p e g m r hr t ζ, zpow_mul, zpow_natCast]

end GaloisCohomology

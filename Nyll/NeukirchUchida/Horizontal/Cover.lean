/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Mathlib.RingTheory.DedekindDomain.IntegralClosure
public import Nyll.NeukirchUchida.Horizontal.Curve

/-!
# Specializing a finite cover of a rational function field

The integral closure of the polynomial ring supplies a normal affine curve.
One place above each rational value of the parameter suffices for simultaneous
specialization of any finite set of functions.
-/

public section

namespace Nyll.NeukirchUchida.Horizontal

open IsDedekindDomain HeightOneSpectrum Polynomial Filter IsLocalRing WithZero

variable (k K : Type*) [Field k] [Field K] [Algebra k K]
    [Algebra (RatFunc k) K] [IsScalarTower k (RatFunc k) K]
    [FiniteDimensional (RatFunc k) K] [Algebra.IsSeparable (RatFunc k) K]

/-- Specializations indexed by the affine line, with finite residue degrees
and normalized discrete valuations. -/
theorem exists_valuations_over_line :
    ∃ v : k → Valuation K ℤᵐ⁰,
      Function.Injective (fun c ↦ (v c).valuationSubring) ∧
      (∀ c : k, Function.Surjective (v c) ∧ (v c).IsTrivialOn k ∧
        v c (algebraMap (RatFunc k) K RatFunc.X - algebraMap k K c) < 1 ∧
        ∃ _ : Algebra k (ResidueField (v c).valuationSubring),
          FiniteDimensional k (ResidueField (v c).valuationSubring)) ∧
      ∀ x : K, x ≠ 0 → ∀ᶠ c in cofinite, v c x = 1 := by
  let := Algebra.compHom K (algebraMap k[X] (RatFunc k))
  have : IsScalarTower k[X] (RatFunc k) K := .of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower k k[X] K := .to₁₂₄ k k[X] (RatFunc k) K
  let R := integralClosure k[X] K
  have : IsDedekindDomain R := integralClosure.isDedekindDomain k[X] (RatFunc k) K
  have : IsFractionRing R K :=
    IsIntegralClosure.isFractionRing_of_finite_extension k[X] (RatFunc k) K R
  have : Module.Finite k[X] R := IsIntegralClosure.finite k[X] (RatFunc k) K R
  have : FaithfulSMul k[X] K := (faithfulSMul_iff_algebraMap_injective _ _).mpr
    ((algebraMap (RatFunc k) K).injective.comp (RatFunc.algebraMap_injective k))
  have : FaithfulSMul k[X] R := .tower_bot _ _ K
  have : Algebra.FiniteType k R :=
    Algebra.FiniteType.trans (inferInstance : Algebra.FiniteType k k[X]) inferInstance
  obtain ⟨p, hp⟩ := exists_points_over_line k R
  refine ⟨fun c ↦ (p c).valuation K,
    (valuationSubring_valuation_injective K).comp p.injective, fun c ↦ ?_,
    fun x hx ↦ p.injective.tendsto_cofinite.eventually (eventually_valuation_eq_one R K hx)⟩
  refine ⟨valuation_surjective K _, inferInstance, ?_, finite_residue k R K _⟩
  have he : algebraMap k[X] K (X - C c) =
      algebraMap (RatFunc k) K RatFunc.X - algebraMap k K c := by
    rw [map_sub, IsScalarTower.algebraMap_apply k[X] (RatFunc k) K X,
      RatFunc.algebraMap_X, IsScalarTower.algebraMap_apply k k[X] K]
    rfl
  rw [← he, IsScalarTower.algebraMap_apply k[X] R K, valuation_lt_one_iff_mem,
    ← Ideal.mem_under k[X], hp]
  exact Ideal.mem_span_singleton_self _

end Nyll.NeukirchUchida.Horizontal

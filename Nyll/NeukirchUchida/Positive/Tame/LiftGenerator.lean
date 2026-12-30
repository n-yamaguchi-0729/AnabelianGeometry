/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.Tame.TotallyRamified
public import Nyll.ValuedFieldTheory.Ramification.InertiaLifting
public import Nyll.ValuedFieldTheory.Valuation.Subring.AlgebraicCoarsening

/-! # Lifting a totally ramified prime cyclic subextension -/

public section

namespace Nyll.NeukirchUchida.Positive

open Polynomial

universe u

variable {F E A : Type u} [Field F] [Field E] [Field A] [Algebra F E] [Algebra F A]
    [IsAlgClosure F A] {ℓ : ℕ} [hℓ : Fact ℓ.Prime] {U : ValuationSubring A}
    {a ζ : F}

private theorem lift_generator [Algebra E A] [IsScalarTower F E A]
    [IsGalois F E] [FiniteDimensional F E] [IsCyclic Gal(E/F)] [NeZero (ℓ : E)]
    (hζ : IsPrimitiveRoot ζ ℓ) (hd : Module.finrank F E = ℓ)
    {x : E} (hx : x ≠ 0) (he : x ^ ℓ = algebraMap F E a)
    (hn : ∀ b : F, U.valuation (algebraMap F A (b ^ ℓ)) ≠ U.valuation (algebraMap F A a)) :
    ∃ g ∈ U.inertiaSubgroup F, ∃ u : A, u ^ ℓ = algebraMap F A a ∧
      g.val u ≠ u ∧ (g.val ^ ℓ) u = u := by
  let W := U.comap (algebraMap E A)
  have hv (b : F) : W.valuation (algebraMap F E b) ≠ W.valuation x := by
    intro h
    apply hn b
    have h' := (U.valuation_comap_isEquiv (algebraMap E A)).eq_iff.mpr h
    change U.valuation (algebraMap E A (algebraMap F E b)) = U.valuation (algebraMap E A x) at h'
    rw [IsScalarTower.algebraMap_apply F E A, IsScalarTower.algebraMap_apply F E A a, ← he,
      map_pow, map_pow, map_pow, map_pow, map_pow, h']
  obtain ⟨t, hi, ht, hm⟩ := ramified_generator hζ hd hx he hv
  obtain ⟨σ, hs, hs'⟩ := ValuationSubring.exists_inertia_lift_at F U t.val
    ((W.mem_inertiaSubgroupIn_iff F).mpr ⟨t, hi, rfl⟩)
  obtain ⟨g, hg, rfl⟩ := (U.mem_inertiaSubgroupIn_iff F).mp hs
  refine ⟨g, hg, algebraMap E A x, ?_, fun h ↦ hm ((algebraMap E A).injective
    ((hs' x).symm.trans h)), ?_⟩
  · rw [← map_pow, he, ← IsScalarTower.algebraMap_apply F E A]
  have hp (n : ℕ) : (g.val ^ n) (algebraMap E A x) = algebraMap E A ((t.val ^ n) x) := by
    induction n with
    | zero => rw [pow_zero, pow_zero, AlgEquiv.one_apply, AlgEquiv.one_apply]
    | succ n ih =>
      rw [pow_succ', pow_succ', AlgEquiv.mul_apply, AlgEquiv.mul_apply, ih, hs']
  rw [hp, ht, AlgEquiv.one_apply]

/-- Adjoining a prime radical of a class with indivisible value
gives an orbit of prime length in absolute inertia. -/
theorem inertia_prime_orbit_root [NeZero (ℓ : F)] (hζ : IsPrimitiveRoot ζ ℓ)
    (hn : ∀ b : F, U.valuation (algebraMap F A (b ^ ℓ)) ≠ U.valuation (algebraMap F A a)) :
    ∃ g ∈ U.inertiaSubgroup F, ∃ u : A, u ^ ℓ = algebraMap F A a ∧
      g.val u ≠ u ∧ (g.val ^ ℓ) u = u := by
  have : IsAlgClosed A := IsAlgClosure.isAlgClosed F
  have : NeZero ℓ := ⟨hℓ.out.ne_zero⟩
  have hζ' : (primitiveRoots ℓ F).Nonempty := ⟨ζ, (mem_primitiveRoots hℓ.out.pos).mpr hζ⟩
  have hr := irreducible_X_pow_sub_C_of_prime hℓ.out
    (a := a) (fun b e ↦ hn b (by rw [e]))
  have := Fact.mk hr
  let E := AdjoinRoot (Polynomial.X ^ ℓ - C a)
  have : IsSplittingField F E (Polynomial.X ^ ℓ - C a) :=
    isSplittingField_AdjoinRoot_X_pow_sub_C hζ' hr
  have := IsSplittingField.finiteDimensional E (Polynomial.X ^ ℓ - C a)
  have := isGalois_of_isSplittingField_X_pow_sub_C hζ' hr E
  have := isCyclic_of_isSplittingField_X_pow_sub_C hζ' hr E
  have : NeZero (ℓ : E) := ⟨by
    rw [← map_natCast (algebraMap F E)]
    exact (_root_.map_ne_zero (algebraMap F E)).mpr (NeZero.ne _)⟩
  let i : E →ₐ[F] A := IsAlgClosed.lift
  let := i.toRingHom.toAlgebra
  have : IsScalarTower F E A := IsScalarTower.of_algebraMap_eq fun b ↦ (i.commutes b).symm
  exact lift_generator hζ (finrank_of_isSplittingField_X_pow_sub_C hζ' hr E)
    (root_X_pow_sub_C_ne_zero hℓ.out.one_lt a) (root_X_pow_sub_C_pow ℓ a) hn

/-- In particular, the inertia group has a prime orbit. -/
theorem inertia_prime_orbit [NeZero (ℓ : F)] (hζ : IsPrimitiveRoot ζ ℓ)
    (hn : ∀ b : F, U.valuation (algebraMap F A (b ^ ℓ)) ≠ U.valuation (algebraMap F A a)) :
    ∃ g ∈ U.inertiaSubgroup F, ∃ u : A, g.val u ≠ u ∧ (g.val ^ ℓ) u = u := by
  obtain ⟨g, hg, x, _, hm, he⟩ := inertia_prime_orbit_root hζ hn
  exact ⟨g, hg, x, hm, he⟩

end Nyll.NeukirchUchida.Positive

/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.Curve.Uniformizer
public import Nyll.NeukirchUchida.Positive.Tame.LiftGenerator
public import Nyll.NeukirchUchida.Positive.Tame.Decomposition
public import Nyll.NeukirchUchida.Positive.KummerDescent
public import Nyll.NeukirchUchida.Positive.SeparableGalois
public import Nyll.NeukirchUchida.Rigid.Primary
public import Nyll.ValuedFieldTheory.Ramification.HilbertRamification.BaseChange
/-! # Nontrivial primary inertia at every place of a function field -/

public section

namespace Nyll.NeukirchUchida.Positive

open Nyll.NeukirchUchida.Cyclotomic
open RamificationTheory.HilbertRamification.ValuationSubring
open HilbertRamification.ValuationSubring

variable {K A : Type*} [Field K] [Field A] [Algebra K A] [IsAlgClosure K A]
    {U : ValuationSubring A} {ℓ : ℕ} [hℓ : Fact ℓ.Prime]

/-- A prime inertia orbit has a primary element moving the same point. -/
theorem primary_of_orbit (g : U.decompositionSubgroup K) (hg : g ∈ U.inertiaSubgroup K)
    {x : A} (hm : g.val x ≠ x) (he : (g.val ^ ℓ) x = x) :
    ∃ t ∈ U.inertiaSubgroup K, IsPElement ℓ t.val ∧ t.val x ≠ x := by
  have : CompactSpace Gal(A/K) := (separableGalois K A).symm.toHomeomorph.compactSpace
  let J : OpenSubgroup Gal(A/K) :=
    ⟨MulAction.stabilizer Gal(A/K) x, stabilizer_isOpen_of_isIntegral x⟩
  have hd (n : ℕ) (hn : g.val ^ n ∈ J) : ℓ ∣ n := by
    have h : MulAction.period g.val x ∣ ℓ := MulAction.pow_smul_eq_iff_period_dvd.mp he
    have h' := (Nat.dvd_prime hℓ.out).mp h
    have hi : MulAction.period g.val x ∣ n := MulAction.pow_smul_eq_iff_period_dvd.mp hn
    rcases h' with h' | h'
    · have hu : g.val ^ 1 • x = x := MulAction.pow_smul_eq_iff_period_dvd.mpr h'.dvd
      rw [pow_one] at hu
      exact False.elim (hm hu)
    rwa [h'] at hi
  obtain ⟨_, ⟨t, hi, rfl⟩, ht, hn⟩ := Rigid.exists_primary_outside hℓ.out
    (inertiaGroupInAut_isClosed K U) (show g.val ∈ inertiaGroupInAut K U from ⟨g, hg, rfl⟩) J hd
  exact ⟨t, hi, ht, hn⟩

variable (k : Type*) [Field k] [Finite k] [Algebra k K] [Algebra (RatFunc k) K]
    [IsScalarTower k (RatFunc k) K] [FunctionField k K]
    {p : ℕ} [hp : Fact p.Prime] [CharP K p]

include k in
/-- Adjoin the roots of unity first, then take a uniformizer in that
finite extension. No unramifiedness of the first step is needed. -/
theorem curve_witness (hne : ℓ ≠ p) (hu : U ≠ ⊤) :
    ∃ t ∈ U.inertiaSubgroup K, IsPElement ℓ t.val ∧ t.val ≠ 1 := by
  have : IsAlgClosed A := IsAlgClosure.isAlgClosed K
  have : CharP A p := charP_of_injective_ringHom (algebraMap K A).injective p
  have hc := (Nat.coprime_primes hp.out hℓ.out).mpr hne.symm
  have := neZero_cast A hc
  obtain ⟨ζ, hζ⟩ := primitive_power (ℓ := ℓ) A 1
  rw [pow_one] at hζ
  let F := IntermediateField.adjoin K {ζ}
  have : FiniteDimensional K F := IntermediateField.adjoin.finiteDimensional
    (Algebra.IsIntegral.isIntegral ζ)
  let := ((algebraMap K F).comp (algebraMap (RatFunc k) K)).toAlgebra
  let := ((algebraMap K F).comp (algebraMap k K)).toAlgebra
  have : IsScalarTower (RatFunc k) K F := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower k (RatFunc k) F := IsScalarTower.of_algebraMap_eq fun x ↦
    congrArg (algebraMap K F) (IsScalarTower.algebraMap_apply k (RatFunc k) K x)
  have : FunctionField k F := FiniteDimensional.trans (RatFunc k) K F
  have : IsAlgClosure F A := ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := K) _⟩
  have : CharP F p := charP_of_injective_ringHom (algebraMap K F).injective p
  have := neZero_cast F hc
  let z : F := ⟨ζ, IntermediateField.mem_adjoin_simple_self K ζ⟩
  have hz : IsPrimitiveRoot z ℓ :=
    IsPrimitiveRoot.of_map_of_injective (f := algebraMap F A) hζ (algebraMap F A).injective
  obtain ⟨a, -, ha⟩ := indivisible_value (F := F) k U hu hℓ.out
  obtain ⟨g, hi, x, hm, he⟩ := inertia_prime_orbit hz ha
  have hs : ∀ y ∈ U, U.valuation (g.val.restrictScalars K y - y) < 1 := by
    intro y hy
    exact U.mem_nonunits_iff.mp ((mem_inertiaGroup_iff_sub_mem_nonunits U g).mp hi ⟨y, hy⟩)
  obtain ⟨s, hs', he'⟩ := inertia_of_difference hs
  have hsx : (s.val ^ ℓ) x = x := by
    rw [he']
    change ((AlgEquiv.restrictScalarsHom K g.val) ^ ℓ) x = x
    rw [← map_pow]
    exact he
  obtain ⟨t, ht, hp, h⟩ := primary_of_orbit s hs' (x := x) (by rw [he']; exact hm) hsx
  exact ⟨t, ht, hp, fun e ↦ h (by rw [e]; rfl)⟩

end Nyll.NeukirchUchida.Positive

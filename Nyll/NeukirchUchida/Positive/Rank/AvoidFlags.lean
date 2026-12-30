/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.Rank.FiniteFlags
public import Nyll.AlgebraicCurves.Places.Orders.FiniteSetOfOrdNeZeroFiniteDimensional
import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-! # Full-rank specializations avoiding finitely many poles -/

public section

namespace Nyll.NeukirchUchida.Positive

open AlgebraicCurve IsLocalRing

variable {K : Type*} [Field K]

open IsDedekindDomain Polynomial AlgebraicCurve.RationalFunctionField in
private theorem infinite_polynomial_primes (k : Type*) [Field k] :
    Infinite (HeightOneSpectrum (Polynomial k)) := by
  classical
  apply not_finite_iff_infinite.mp
  intro hf
  let _ := Fintype.ofFinite (HeightOneSpectrum (Polynomial k))
  choose f hi he using exists_irreducible_span k
  let F := ∏ w, f w
  have hn : F ≠ 0 := Finset.prod_ne_zero_iff.mpr fun w _ ↦ (hi w).ne_zero
  have hd : 0 < (X * F + 1).natDegree := by
    rw [natDegree_add_one, natDegree_X_mul hn]
    exact Nat.succ_pos _
  obtain ⟨q, hq, hdq⟩ := exists_irreducible_of_natDegree_pos hd
  let w := heightOneSpectrumOfIrreducible k hq
  have hm : f w ∈ w.asIdeal := by rw [he]; exact Ideal.subset_span (by rfl)
  have hdw : q ∣ f w := Ideal.mem_span_singleton.mp hm
  have hdF : q ∣ F := hdw.trans (Finset.dvd_prod_of_mem f (Finset.mem_univ w))
  exact hq.not_isUnit (isUnit_of_dvd_one ((dvd_add_right (dvd_mul_of_dvd_right hdF X)).mp hdq))

private theorem infinite_curve_places (k : Type*) [Field k] [Algebra k K]
    [Algebra (RatFunc k) K] [IsScalarTower k (RatFunc k) K] [FunctionField k K] :
    Infinite (Place k K) := by
  classical
  have : Infinite (Place k (RatFunc k)) :=
    have := infinite_polynomial_primes k
    Infinite.of_injective _ (Place.ofHeightOneSpectrum_injective
      (R := Polynomial k) (K := k) (F := RatFunc k))
  apply Infinite.of_surjective (fun v : Place k K ↦ v.restrict (RatFunc k))
  intro w
  obtain ⟨V, hv⟩ := Horizontal.prolong (A := K) w.toValuationSubring
  have hm (a : k) : algebraMap k K a ∈ V := by
    rw [IsScalarTower.algebraMap_apply k (RatFunc k) K, ← ValuationSubring.mem_comap, hv]
    exact w.algebraMap_mem' a
  have hn : V ≠ ⊤ := by
    intro e
    apply w.ne_top'
    rw [← hv, e]
    exact top_unique fun _ _ ↦ ValuationSubring.mem_top _
  have := FunctionField.FiniteDimensional.adjoin_algebraMap_X (F := k) (K := K)
  let v : Place k K := ⟨V, hm, hn, ValuationSubring.isPrincipalIdealRing_of_finiteDimensional_adjoin
    (K := k) (algebraMap (RatFunc k) K RatFunc.X) V hm hn⟩
  exact ⟨v, Place.ext hv⟩

/-- A finite set of functions is regular at a place of finite degree,
including for arbitrary imperfect fields of definition. -/
theorem place_avoiding (k : Type*) [Field k] [Algebra k K]
    [Algebra (RatFunc k) K] [IsScalarTower k (RatFunc k) K] [FunctionField k K]
    {s : Set K} (hs : s.Finite) :
    ∃ v : Place k K, Module.Finite k v.ResidueField ∧ s ⊆ v.toValuationSubring := by
  have := infinite_curve_places (K := K) k
  have : HasPrincipalDivisors k (RatFunc k) := RationalFunctionField.hasPrincipalDivisors k
  have hf : (⋃ x ∈ s, {v : Place k K | x ∉ v.toValuationSubring}).Finite := by
    apply hs.biUnion
    intro x _
    by_cases hx : x = 0
    · simp only [hx, zero_mem, not_true_eq_false, Set.ofPred_false, Set.finite_empty]
    apply (finite_setOf_ord_ne_zero_of_finite_extension (K := k) (F := RatFunc k) hx).subset
    intro v hv
    exact fun he ↦ hv ((v.mem_iff_ord_nonneg hx).mpr (le_of_eq he.symm))
  obtain ⟨v, hv⟩ := hf.exists_notMem
  have hr := instIsCurveOverRatFunc k
  have : Module.Finite k (v.restrict (RatFunc k)).ResidueField := hr.finiteResidue _
  have : Module.Finite (v.restrict (RatFunc k)).ResidueField v.ResidueField :=
    Place.finite_residueField_of_finiteDimensional v
  refine ⟨v, Module.Finite.trans (v.restrict (RatFunc k)).ResidueField v.ResidueField,
    fun x hx ↦ ?_⟩
  by_contra hn
  exact hv (Set.mem_iUnion₂.mpr ⟨x, hx, hn⟩)

variable {k : Type*} [Field k] [Algebra k K] [Algebra.EssFiniteType k K]

/-- Every finite collection is integral at a full-rank valuation.
Inverting the collection as well makes the nonzero entries units. -/
theorem integral_flag {d : ℕ} (hd : Algebra.trdeg k K = d) (s : Set K) (hs : s.Finite) :
    ∃ V : ValuationSubring K, (∃ x : Fin d → Kˣ, IndependentValuesMod V 2 x) ∧ s ⊆ V := by
  induction d generalizing K with
  | zero =>
    exact ⟨⊤, ⟨Fin.elim0, fun _ _ _ i ↦ i.elim0⟩, fun x _ ↦ ValuationSubring.mem_top x⟩
  | succ d ih =>
    have ht : ∃ t : K, Transcendental k t := by
      by_contra! h
      have : Algebra.IsAlgebraic k K := ⟨h⟩
      have he : ((d + 1 : ℕ) : Cardinal) = 0 := hd.symm.trans trdeg_eq_zero
      exact d.succ_ne_zero (Nat.cast_eq_zero.mp he)
    obtain ⟨t, ht⟩ := ht
    obtain ⟨F, hf, hdeg, _, _, _, _⟩ := exists_curve_parameter ht
    obtain ⟨v, hv, hs'⟩ := place_avoiding F hs
    let R := v.ResidueField
    let _ : Algebra k R := ((algebraMap F R).comp (algebraMap k F)).toAlgebra
    have : IsScalarTower k F R := IsScalarTower.of_algebraMap_eq (fun _ ↦ rfl)
    have : Algebra.EssFiniteType k R := Algebra.EssFiniteType.comp k F R
    have he : Algebra.trdeg k R = d := by
      rw [← trdeg_add_eq k F, trdeg_eq_zero (R := F), add_zero, ← Cardinal.add_one_inj,
        hdeg, hd, Nat.cast_succ]
    let V := v.toValuationSubring
    let t := ((↑) : V → K) ⁻¹' s
    have ht : t.Finite := hs.preimage Subtype.val_injective.injOn
    obtain ⟨W, ⟨x, hx⟩, hw⟩ := ih he _ (ht.image (residue V))
    obtain ⟨U, hle, hu, _⟩ := Horizontal.exists_refinement V W
    refine ⟨U, hx.refine (v := v) (by decide) hle hu, fun a ha ↦ ?_⟩
    exact (hu ⟨a, hs' ha⟩).mpr (hw ⟨⟨a, hs' ha⟩, ha, rfl⟩)

end Nyll.NeukirchUchida.Positive

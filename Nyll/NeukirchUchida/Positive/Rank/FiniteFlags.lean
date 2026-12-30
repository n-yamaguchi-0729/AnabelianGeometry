/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.Rank.FlagValues
public import Nyll.NeukirchUchida.Transcendental
public import Nyll.NeukirchUchida.Horizontal.Prolongation
public import Nyll.NeukirchUchida.Positive.Curve.Places

/-! # Flags of full rank with finite residue field -/

public section

namespace Nyll.NeukirchUchida.Positive

open AlgebraicCurve IsLocalRing

variable {K : Type*} [Field K]

private theorem finite_residue_degree (k : Type*) [Field k] [Algebra k K]
    [Algebra (RatFunc k) K] [IsScalarTower k (RatFunc k) K] [FunctionField k K]
    (v : Place k K) : Module.Finite k v.ResidueField := by
  have hr := instIsCurveOverRatFunc k
  have : Module.Finite k (v.restrict (RatFunc k)).ResidueField := hr.finiteResidue _
  have : Module.Finite (v.restrict (RatFunc k)).ResidueField v.ResidueField :=
    Place.finite_residueField_of_finiteDimensional v
  exact Module.Finite.trans (v.restrict (RatFunc k)).ResidueField v.ResidueField

/-- Even over imperfect constants, the rational function field has a
place and any prolongation to a finite extension has finite residue
degree. Use the pole at infinity and prolong it without a separability
assumption on the extension. -/
theorem exists_place_finite_degree (k : Type*) [Field k] [Algebra k K]
    [Algebra (RatFunc k) K] [IsScalarTower k (RatFunc k) K] [FunctionField k K] :
    ∃ v : Place k K, Module.Finite k v.ResidueField := by
  classical
  let w := RationalFunctionField.placeInfty k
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
  exact ⟨v, finite_residue_degree k v⟩

variable {k : Type*} [Field k] [Finite k] [Algebra k K] [Algebra.EssFiniteType k K]

/-- Over a finite field there is a flag of full transcendence rank
whose last residue field is finite. Its values remain independent
modulo any prescribed positive power. -/
theorem exists_finite_flag {d n : ℕ} (hn : n ≠ 0) (hd : Algebra.trdeg k K = d) :
    ∃ V : ValuationSubring K, Finite (ResidueField V) ∧
      ∃ x : Fin d → Kˣ, IndependentValuesMod V n x := by
  induction d generalizing K with
  | zero =>
    have : Algebra.IsAlgebraic k K := trdeg_eq_zero_iff.mp (hd.trans Nat.cast_zero)
    have : Module.Finite k K := Algebra.finite_of_essFiniteType_of_isAlgebraic
    have : Finite K := Module.finite_of_finite k
    let V : ValuationSubring K := ⊤
    exact ⟨V, Finite.of_surjective (residue V) residue_surjective,
      Fin.elim0, fun _ _ _ i ↦ i.elim0⟩
  | succ d ih =>
    have ht : ∃ t : K, Transcendental k t := by
      by_contra! h
      have : Algebra.IsAlgebraic k K := ⟨h⟩
      have he : ((d + 1 : ℕ) : Cardinal) = 0 := hd.symm.trans trdeg_eq_zero
      exact d.succ_ne_zero (Nat.cast_eq_zero.mp he)
    obtain ⟨t, ht⟩ := ht
    obtain ⟨F, hf, hdeg, _, _, _, _⟩ := exists_curve_parameter ht
    obtain ⟨v, hv⟩ := exists_place_finite_degree (K := K) F
    let R := v.ResidueField
    let _ : Algebra k R := ((algebraMap F R).comp (algebraMap k F)).toAlgebra
    have : IsScalarTower k F R := IsScalarTower.of_algebraMap_eq (fun _ ↦ rfl)
    have : Algebra.EssFiniteType k R := Algebra.EssFiniteType.comp k F R
    have he : Algebra.trdeg k R = d := by
      rw [← trdeg_add_eq k F, trdeg_eq_zero (R := F), add_zero, ← Cardinal.add_one_inj,
        hdeg, hd, Nat.cast_succ]
    obtain ⟨W, hw, x, hx⟩ := ih he
    obtain ⟨U, hle, hu, e, _⟩ := Horizontal.exists_refinement v.toValuationSubring W
    exact ⟨U, Finite.of_injective e e.injective, hx.refine (v := v) hn hle hu⟩

end Nyll.NeukirchUchida.Positive

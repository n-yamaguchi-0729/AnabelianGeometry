/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Cohomology.RiemannRoch.Genus.AdelicGenus
public import Nyll.AlgebraicCurves.Cohomology.RiemannRoch.Spaces.FiniteDimensionalLSpaceZero
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Nyll.AlgebraicCurves.Divisors.Principal.PrincipalHom

/-!
# Simultaneous vanishing of finitely many Riemann–Roch spaces

For finitely many divisors with section dimensions at most `n`, choose exactly `n` distinct
places in any prescribed infinite set so that subtracting their sum kills every section space.
At a place outside the zero locus of a nonzero section, the quotient by the space of
sections vanishing at that place has positive dimension. One can add a place outside the
finite union of these zero loci at each step.

No Riemann–Roch identity or algebraic closedness is required: finite dimensionality comes from
the existing curve-function-field producer. Over an algebraically closed base the selected
places have degree one, as needed in Tamagawa's Claims 4.12 and 4.14.
-/

@[expose] public section

noncomputable section

open AlgebraicCurve Module

namespace AnabelianGeometry.FunctionField

variable {K F : Type*} [Field K] [Field F] [Algebra K F] [IsCurveOver K F]

private theorem exists_finset_ell_sub_single_le
    [FiniteDimensional K (LSpace (0 : Divisor K F))] (D : Divisor K F) :
    ∃ B : Finset (Place K F),
      ∀ P ∉ B, ell (D - Finsupp.single P 1) ≤ ell D - 1 := by
  classical
  have : FiniteDimensional K (LSpace D) := finiteDimensional_lSpace D
  have hsub (P : Place K F) : LSpace (D - Finsupp.single P 1) ≤ LSpace D :=
    lSpace_mono (sub_le_self _ (Finsupp.single_nonneg.mpr zero_le_one))
  by_cases hd : ell D = 0
  · refine ⟨∅, fun P _ ↦ ?_⟩
    have hle : ell (D - Finsupp.single P 1) ≤ ell D := Submodule.finrank_mono (hsub P)
    rw [hd] at hle ⊢
    exact hle
  have hb : 0 < ell D := Nat.pos_of_ne_zero hd
  let basis := Module.finBasis K (LSpace D)
  let f : LSpace D := basis ⟨0, hb⟩
  have hf : (f : F) ≠ 0 := fun h ↦ basis.ne_zero _ (Subtype.ext h)
  let E := D + Divisor.divOf (K := K) (f : F)
  refine ⟨E.support, fun P hP ↦ ?_⟩
  let V := LSpace (D - Finsupp.single P 1)
  let W := V.comap (LSpace D).subtype
  have hEP : D P + P.ord (f : F) = 0 := by
    have h := Finsupp.notMem_support_iff.mp hP
    simpa only [E, add_apply, Divisor.divOf_apply hf P] using h
  have hclass : W.mkQ f ≠ 0 := by
    intro hzero
    have hm : f ∈ W := by
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hzero
      exact hzero
    have h := ((mem_lSpace_iff_ord.mp (show (f : F) ∈ V from hm)).resolve_left hf) P
    rw [sub_apply, Finsupp.single_eq_same] at h
    omega
  have : Nontrivial (LSpace D ⧸ W) := nontrivial_of_ne _ _ hclass
  have hpos : 0 < finrank K (LSpace D ⧸ W) := Module.finrank_pos
  have hdims := W.finrank_quotient_add_finrank
  have hdimW := (Submodule.comapSubtypeEquivOfLe (hsub P)).finrank_eq
  change finrank K W = ell (D - Finsupp.single P 1) at hdimW
  rw [hdimW] at hdims
  change _ + _ = ell D at hdims
  omega

private theorem exists_finset_simultaneous_ell_eq_zero_aux
    [FiniteDimensional K (LSpace (0 : Divisor K F))]
    {ι : Type*} [Finite ι] (n : ℕ) (D : ι → Divisor K F)
    (hD : ∀ i, ell (D i) ≤ n) (S : Set (Place K F)) (hS : S.Infinite) :
    ∃ T : Finset (Place K F), (↑T : Set (Place K F)) ⊆ S ∧ T.card = n ∧
      ∀ i, ell (D i - ∑ P ∈ T, Finsupp.single P 1) = 0 := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  have choosePlaces (m : ℕ) (hm : m ≤ n) :
      ∃ T : Finset (Place K F), (↑T : Set (Place K F)) ⊆ S ∧ T.card = m ∧
        ∀ i, ell (D i - ∑ P ∈ T, Finsupp.single P 1) ≤ n - m := by
    induction m with
    | zero =>
      exact ⟨∅, by rw [Finset.coe_empty]; exact Set.empty_subset S, rfl,
        fun i ↦ by simpa only [Finset.sum_empty, sub_zero, Nat.sub_zero] using hD i⟩
    | succ m ih =>
      obtain ⟨T, hTS, hTc, hT⟩ := ih (Nat.le_of_succ_le hm)
      let E (i : ι) := D i - ∑ P ∈ T, Finsupp.single P 1
      choose B hB using fun i ↦ exists_finset_ell_sub_single_le (E i)
      let U := T ∪ (Finset.univ.biUnion B)
      obtain ⟨P, hPS, hPU⟩ := (hS.sdiff U.finite_toSet).nonempty
      have hPT : P ∉ T := fun h ↦ hPU (Finset.mem_union_left _ h)
      refine ⟨insert P T, ?_, (Finset.card_insert_of_notMem hPT).trans (congrArg Nat.succ hTc), ?_⟩
      · intro Q hQ
        exact (Finset.mem_insert.mp hQ).elim (fun h ↦ h ▸ hPS) (fun h ↦ hTS h)
      · intro i
        have hgood : P ∉ B i := fun h ↦ hPU
          (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, h⟩))
        have hdim := hB i P hgood
        have hprev : ell (E i) ≤ n - m := hT i
        rw [Finset.sum_insert hPT, add_comm, ← sub_sub]
        change ell (E i - Finsupp.single P 1) ≤ n - (m + 1)
        omega
  obtain ⟨T, hTS, hc, hT⟩ := choosePlaces n le_rfl
  exact ⟨T, hTS, hc, fun i ↦ Nat.eq_zero_of_le_zero (Nat.sub_self n ▸ hT i)⟩

/-- Simultaneously kill finitely many section spaces by exactly `n` distinct allowed places.
The finite-dimensionality needed for strict dimension drops is obtained from the existing
function-field theorem, rather than assumed as a Riemann–Roch identity. -/
theorem exists_finset_simultaneous_ell_eq_zero [Algebra.EssFiniteType K F]
    {ι : Type*} [Finite ι] (n : ℕ) (D : ι → Divisor K F)
    (hD : ∀ i, ell (D i) ≤ n) (S : Set (Place K F)) (hS : S.Infinite) :
    ∃ T : Finset (Place K F), (↑T : Set (Place K F)) ⊆ S ∧ T.card = n ∧
      ∀ i, ell (D i - ∑ P ∈ T, Finsupp.single P 1) = 0 := by
  obtain ⟨P, _⟩ := hS.nonempty
  have : Nonempty (Place K F) := ⟨P⟩
  have : FiniteDimensional K (LSpace (0 : Divisor K F)) :=
    finiteDimensional_lSpace_zero K F
  exact exists_finset_simultaneous_ell_eq_zero_aux n D hD S hS

/-- The simultaneous choice can also avoid any prescribed finite set. -/
theorem exists_finset_simultaneous_ell_eq_zero_avoiding [Algebra.EssFiniteType K F]
    {ι : Type*} [Finite ι] (n : ℕ) (D : ι → Divisor K F)
    (hD : ∀ i, ell (D i) ≤ n) (S : Set (Place K F)) (hS : S.Infinite)
    (B : Finset (Place K F)) :
    ∃ T : Finset (Place K F), (↑T : Set (Place K F)) ⊆ S ∧ T.card = n ∧
      Disjoint T B ∧ ∀ i, ell (D i - ∑ P ∈ T, Finsupp.single P 1) = 0 := by
  obtain ⟨T, hTS, hTcard, hTell⟩ :=
    exists_finset_simultaneous_ell_eq_zero n D hD
      (S \ (B : Set (Place K F))) (hS.sdiff B.finite_toSet)
  refine ⟨T, fun P hP => (hTS hP).1, hTcard, ?_, hTell⟩
  exact Finset.disjoint_left.mpr (fun P hPT hPB => (hTS hPT).2 hPB)

end AnabelianGeometry.FunctionField

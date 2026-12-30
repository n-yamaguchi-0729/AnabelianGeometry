/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Sort
public import Mathlib.LinearAlgebra.Finsupp.LSum
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.RingTheory.Finiteness.Basic
public import Mathlib.RingTheory.Finiteness.Finsupp
public import Nyll.SchemeTheory.Cohomology.Cech.ProjSpaceCechTwist

import Mathlib.LinearAlgebra.Finsupp.Span

public import StacksFrontier.AlgebraicGeometry.ProjectiveSpace.Cohomology.OrderedChartIndexing
public import StacksFrontier.AlgebraicGeometry.ProjectiveSpace.Cohomology.TwistCechCases
public import Nyll.SchemeTheory.HomologicalAlgebra.LinearCochainEquiv

/-!
# Projective twist cohomology via the Stacks Laurent complex

On each intersection, forgetting the proof that a monomial is allowed embeds the
section module in all Laurent polynomials. The range is precisely the Stacks chart.
In these coordinates all face maps are inclusions, so the comparison respects signs.
-/

@[expose] public section

noncomputable section

universe u

namespace ProjSpaceCech.Twist

open Stacks.ProjectiveSpace.Cohomology

variable (R : Type u) [CommRing R] {n : ℕ} (d : ℤ)

/-- The Laurent comparison restricted to cocycles. -/
def laurentCycles (n q : ℕ) :
    LinearMap.ker (Twist.d R n d q) ≃ₗ[R] LinearMap.ker (laurentCechDiffRestrict R n d q) :=
  LinearEquiv.cochainKernelEquiv (D := fun i => ↥(laurentCechCochains R n d i))
    (Twist.d R n d) (laurentCechDiffRestrict R n d)
    (laurentCoordinates R d n) (laurentCoordinates_d R d n) q

private theorem exact_of_laurent {q : ℕ}
    (exactness : LinearMap.range (laurentCechDiffRestrict R n d q) =
      LinearMap.ker (laurentCechDiffRestrict R n d (q + 1))) :
    Subsingleton (H R n d (q + 1)) := by
  change Subsingleton (↥(LinearMap.ker (Twist.d R n d (q + 1))) ⧸
    (LinearMap.range (Twist.d R n d q)).comap (LinearMap.ker (Twist.d R n d (q + 1))).subtype)
  rw [Submodule.Quotient.subsingleton_iff, Submodule.eq_top_iff']
  intro z
  have member : laurentCoordinates R d n (q + 1) z.val ∈
      LinearMap.range (laurentCechDiffRestrict R n d q) := by
    rw [exactness]
    exact (laurentCycles R d n (q + 1) z).property
  obtain ⟨b, hb⟩ := member
  refine Submodule.mem_comap.mpr ⟨(laurentCoordinates R d n q).symm b, ?_⟩
  apply (laurentCoordinates R d n (q + 1)).injective
  rw [laurentCoordinates_d, LinearEquiv.apply_symm_apply]
  exact hb

theorem subsingleton_cohomology_of_lt (R : Type u) [CommRing R]
    (n : ℕ) (d : ℤ) {i : ℕ} (hi : n < i) : Subsingleton (H R n d i) := by
  cases i with
  | zero => exact (Nat.not_lt_zero n hi).elim
  | succ q => exact exact_of_laurent R d (range_laurentCechDiffRestrict_of_ne hi.ne')

theorem subsingleton_cohomology_of_neg_le
    (R : Type u) [CommRing R] (n : ℕ) {d : ℤ} (hd : -(n : ℤ) ≤ d) {i : ℕ} (hi : 1 ≤ i) :
    Subsingleton (H R n d i) := by
  obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hi)
  exact exact_of_laurent R d (range_laurentCechDiffRestrict_of_le hd)

theorem negSupp_ne_univ_of_sum_nonneg {n : ℕ} (a : MonExp n)
    (ha : 0 ≤ ∑ j, a j) : negSupp n a ≠ Finset.univ := by
  intro all
  have empty := (negativeLaurentMonomials_eq_empty_iff n _).mpr
    ((neg_nonpos.mpr (Int.natCast_nonneg n)).trans ha)
  exact Set.eq_empty_iff_forall_notMem.mp empty a
    ⟨rfl, fun j => (mem_negSupp n).mp (all.symm ▸ Finset.mem_univ j)⟩

/-- Nonnegative twists have no positive Čech cohomology, over any
commutative coefficient ring. -/
theorem subsingleton_cohomology_succ_of_nonneg
    (R : Type u) [CommRing R] (n : ℕ) (d : ℤ) (hd : 0 ≤ d) (i : ℕ) :
    Subsingleton (H R n d (i + 1)) :=
  subsingleton_cohomology_of_neg_le R n
    ((neg_nonpos.mpr (Int.natCast_nonneg n)).trans hd) (Nat.succ_le_succ (Nat.zero_le i))

/-- In the top degree every cochain is a cocycle. -/
private def topCycles (m : ℕ) :
    LinearMap.ker (Twist.d R (m + 1) d (m + 1)) ≃ₗ[R]
      laurentCechCochains R (m + 1) d (m + 1) :=
  (laurentCycles R d (m + 1) (m + 1)).trans
    ((LinearEquiv.ofEq (LinearMap.ker (laurentCechDiffRestrict R (m + 1) d (m + 1))) ⊤ (by
      apply top_unique
      intro x _
      have : Subsingleton ↥(laurentCechCochains R (m + 1) d (m + 1 + 1)) :=
        Submodule.subsingleton_iff_eq_bot.mpr (laurentCechCochains_eq_bot (Nat.lt_succ_self _))
      exact LinearMap.mem_ker.mpr (Subsingleton.elim _ _))).trans Submodule.topEquiv)

private def transportQuotient {A B C : Type u}
    [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B] [AddCommGroup C] [Module R C]
    (P : Submodule R A) (Q : Submodule R B) (e : A ≃ₗ[R] B)
    (f : (B ⧸ Q) ≃ₗ[R] C) (h : P.map e.toLinearMap = Q) :
    (A ⧸ P) ≃ₗ[R] C :=
  (Submodule.Quotient.equiv P Q e h).trans f

private def topQuotient (m : ℕ) :
    H R (m + 1) d (m + 1) ≃ₗ[R]
      (twistChart R (m + 1) (-d - (((m + 1 : ℕ) : ℤ) + 1)) ∅ →ₗ[R] R) := by
  refine transportQuotient R
    (A := ↥(LinearMap.ker (Twist.d R (m + 1) d (m + 1))))
    (B := ↥(laurentCechCochains R (m + 1) d (m + 1)))
    ((LinearMap.range (Twist.d R (m + 1) d m)).comap
      (LinearMap.ker (Twist.d R (m + 1) d (m + 1))).subtype)
    (LinearMap.range (laurentCechDiffRestrict R (m + 1) d m)) (topCycles R d m)
    (laurentCechCohomologyTopEquiv R m d) ?_
  ext x
  constructor
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨b, hb⟩ := Submodule.mem_comap.mp hz
    refine ⟨laurentCoordinates R d (m + 1) m b, ?_⟩
    rw [← laurentCoordinates_d, hb]; rfl
  · rintro ⟨b, rfl⟩
    let a := (laurentCoordinates R d (m + 1) m).symm b
    have zero := LinearMap.congr_fun (d_sq R (m + 1) d m) a
    refine ⟨⟨Twist.d R (m + 1) d m a, LinearMap.mem_ker.mpr zero⟩,
      Submodule.mem_comap.mpr ⟨a, rfl⟩, ?_⟩
    exact (laurentCoordinates_d R d _ _ a).trans
      (congrArg _ ((laurentCoordinates R d (m + 1) m).apply_symm_apply b))

private theorem finite_point : Module.Finite R (H R 0 d 0) := by
  have singleton (I : Finset (Fin (0 + 1))) : Subsingleton (Mon 0 d I) := by
    constructor
    intro a b
    apply Subtype.ext
    funext i
    rw [Fin.fin_one_eq_zero i]
    have h := a.property.1.trans b.property.1.symm
    rw [Fin.sum_univ_one, Fin.sum_univ_one] at h
    exact h
  have charts (s : Idx 0 0) : Module.Finite R (Sec R 0 d (Idx.img 0 s)) := by
    have := singleton (Idx.img 0 s)
    exact Module.Finite.finsupp
  have : Module.Finite R (cochain R 0 d 0) := Module.Finite.pi
  have all : LinearMap.ker (Twist.d R 0 d 0) = ⊤ := by
    have := cochain_subsingleton_of_lt R 0 d (Nat.zero_lt_succ 0)
    exact top_unique fun x _ => LinearMap.mem_ker.mpr (Subsingleton.elim _ _)
  change Module.Finite R ↥(LinearMap.ker (Twist.d R 0 d 0))
  rw [all]
  exact Module.Finite.equiv Submodule.topEquiv.symm

theorem finite_cohomology (R : Type u) [CommRing R] (n : ℕ) (d : ℤ) (i : ℕ) :
    Module.Finite R (H R n d i) := by
  classical
  cases i with
  | zero =>
    by_cases pos : 0 < n
    · let coords := (laurentCechCohomologyZeroEquiv (R := R) (d := d) pos).trans
        (laurentCycles R d n 0).symm
      exact Module.Finite.of_basis ((twistChartBasis R n d ∅).map coords)
    · have : n = 0 := Nat.eq_zero_of_not_pos pos
      subst n
      exact finite_point R d
  | succ m =>
    by_cases top : m + 1 = n
    · subst n
      let coords := topQuotient R d m
      let k := -d - (((m + 1 : ℕ) : ℤ) + 1)
      let := Fintype.ofFinite (laurentMonomials (m + 1) k ∅)
      exact Module.Finite.of_basis ((twistChartBasis R (m + 1) k ∅).dualBasis.map coords.symm)
    · have : Subsingleton (H R n d (m + 1)) :=
        exact_of_laurent R d (range_laurentCechDiffRestrict_of_ne top)
      infer_instance

end ProjSpaceCech.Twist

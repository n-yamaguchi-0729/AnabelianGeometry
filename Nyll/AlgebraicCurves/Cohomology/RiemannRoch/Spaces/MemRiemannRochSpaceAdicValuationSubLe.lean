/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Divisors.ClassGroup.ClassGroup
public import Nyll.AlgebraicCurves.Cohomology.Adelic.Repartitions
public import Nyll.AlgebraicCurves.Cohomology.Adelic.Index

/-! # Correcting a repartition by a global function -/

public section

namespace AlgebraicCurve

open WithZero

/-- Orthogonality is the only obstruction to a bounded correction by a function. -/
theorem bounded_correction {K F : Type*} [Field K] [Field F] [Algebra K F]
    (E : Divisor K F) (r : adeleSpace K F) (vanish : ∀ μ ∈ omegaSpace E, μ r = 0) :
    ∃ f : F, r.val - diagonalHom K F f ∈ adeleBdd E := by
  have member : r ∈ adeleBddPrincipal K F E := by
    rw [← Subspace.dualAnnihilator_dualCoannihilator_eq (W := adeleBddPrincipal K F E)]
    exact (Submodule.mem_dualCoannihilator r).mpr vanish
  obtain ⟨a, ha, b, hb, eq⟩ := Submodule.mem_sup.mp member
  obtain ⟨f, hf⟩ := (show b.val ∈ globalSub K F from hb)
  refine ⟨f, ?_⟩
  rw [hf, ← eq, Submodule.coe_add, add_sub_cancel_right]
  exact ha

theorem exists_mem_riemannRochSpace_forall_adicValuation_sub_le_of_forall_omegaSpace
    {K F : Type*} [Field K] [Field F] [Algebra K F]
    (D : AlgebraicCurve.Divisor K F) (T : Finset (AlgebraicCurve.Place K F)) (g :
      AlgebraicCurve.Place K F → F)
    (hg : ∀ x ∈ T, x.adicValuation (g x) ≤ exp (D x))
    (r : ↥(AlgebraicCurve.adeleSpace K F))
    (hrT : ∀ v ∈ T, (r : AlgebraicCurve.Place K F → F) v = g v) (hr0 : ∀ v ∉ T, (r :
      AlgebraicCurve.Place K F → F) v = 0)
    (horth : ∀ μ ∈ AlgebraicCurve.omegaSpace (K := K) (F := F) (D - ∑ x ∈ T, Finsupp.single x 1),
      μ r = 0) :
    ∃ f ∈ AlgebraicCurve.riemannRochSpace (K := K) (F := F) D,
      ∀ x ∈ T, x.adicValuation (f - g x) ≤ exp (D x - 1) := by
  classical
  let Z : Divisor K F := ∑ x ∈ T, Finsupp.single x 1
  obtain ⟨f, correct⟩ := bounded_correction (D - Z) r horth
  have original : r.val ∈ adeleBdd D := by
    intro v
    by_cases inside : v ∈ T
    · rw [hrT v inside]
      exact hg v inside
    rw [hr0 v inside, map_zero]
    exact zero_le
  have nonneg : 0 ≤ Z := Finset.sum_nonneg fun _ _ => Finsupp.single_nonneg.mpr zero_le_one
  have member := (adeleBdd D).sub_mem original
    (adeleBdd_mono (sub_le_self D nonneg) correct)
  rw [sub_sub_cancel] at member
  refine ⟨f, diagonal_mem_adeleBdd_iff.mp member, fun x hx => ?_⟩
  have neg := (adeleBdd (D - Z)).neg_mem correct x
  have coeff : Z x = 1 := by
    simp only [Z, sum_apply, Finsupp.single_apply, Finset.sum_ite_eq, ite_eq_left hx]
  rw [neg_sub, Pi.sub_apply, diagonalHom_apply, hrT x hx, sub_apply, coeff] at neg
  exact neg

end AlgebraicCurve

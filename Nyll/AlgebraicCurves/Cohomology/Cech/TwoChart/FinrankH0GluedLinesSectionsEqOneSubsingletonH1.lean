/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Cohomology.Cech.TwoChart.FinrankH0GluedLinesSections
public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.Algebra.Algebra.Subalgebra.Prod
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.ByContra
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.SplitIfs
public import Nyll.AlgebraicCurves.Cohomology.Cech.TwoChart.GluedLines

/-! # Splitting a Laurent pair with prescribed node values -/

public section

open LaurentPolynomial Polynomial
open AlgebraicCurves.Cohomology.Cech.Proofs.GluedLinesH0OneH1Zero.TwoChartCech.GluedLinesMain

universe u
namespace TwoChartCech

namespace Nodes

variable {k : Type u} [Field k] {s : ℕ}

theorem splitEnds (n : ℤ) (hn : -1 ≤ n) (f : k[T;T⁻¹]) :
    (f - toLaurent (trunc f)) * T (-n) ∈ invPolyPart k := by
  rw [mul_T_mem_invPolyPart_iff]
  intro d hd
  have neg : d < 0 := by
    apply lt_of_not_ge
    intro ge
    apply Finsupp.mem_support_iff.mp hd
    change f.coeff d - (toLaurent (trunc f)).coeff d = 0
    rw [trunc_coeff _ _ ge, sub_self]
  omega

theorem sum_eq (a b lam : Fin s → kˣ) (ha : Function.Injective a) (n m : ℤ)
    (hn : (s : ℤ) ≤ n + 1) (hm : -1 ≤ m) :
    infinity a b lam n m ⊔ positive a b lam = overlap a b lam := by
  refine le_antisymm (sup_le (fun _ h => h.1) (fun _ h => h.1)) ?_
  intro w hw
  let p : Pair k := (toLaurent (trunc w.1), toLaurent (trunc w.2))
  let D := difference a b lam
  obtain ⟨x, hx⟩ := conditions_surjective a b lam n m ha hn (D p)
  let q : Pair k := (embed k n x.1, embed k m x.2)
  have eq : D q = D p := hx
  have agree : GluedCond a b lam (p - q) := (glued _ _ _ _).mpr
    ((map_sub D p q).trans (sub_eq_zero.mpr eq.symm))
  have ok : p - q ∈ positive a b lam := ⟨agree, ((polyPart k).prod (polyPart k)).sub_mem
    (Subalgebra.mem_prod.mpr ⟨toLaurent_mem_polyPart _, toLaurent_mem_polyPart _⟩)
    (Subalgebra.mem_prod.mpr ⟨pos x.1, pos x.2⟩)⟩
  refine Submodule.mem_sup.mpr ⟨w - (p - q), ?_, p - q, ok, sub_add_cancel _ _⟩
  have match_ : GluedCond a b lam (w - (p - q)) := by
    apply (glued _ _ _ _).mpr
    rw [map_sub, (glued a b lam _).mp agree, (glued a b lam w).mp hw, sub_zero]
  refine ⟨match_, ?_, ?_⟩
  · change (w.1 - (p.1 - q.1)) * T (-n) ∈ invPolyPart k
    rw [show w.1 - (p.1 - q.1) = w.1 - p.1 + q.1 by abel, add_mul]
    exact (invPolyPart k).add_mem (splitEnds n (by omega) w.1) (bound x.1)
  · change (w.2 - (p.2 - q.2)) * T (-m) ∈ invPolyPart k
    rw [show w.2 - (p.2 - q.2) = w.2 - p.2 + q.2 by abel, add_mul]
    exact (invPolyPart k).add_mem (splitEnds m hm w.2) (bound x.2)

/-- The quotient description of first cohomology. -/
noncomputable def H1 (a b lam : Fin s → kˣ) (n m : ℤ) : (gluedLinesSections k a b lam n m).H1 ≃ₗ[k]
    AlgebraicCurves.Cohomology.SubmoduleLayers.Layer (infinity a b lam n m ⊔ positive a b lam)
      (overlap a b lam) := by
  let S := gluedLinesSections k a b lam n m
  have range : LinearMap.range S.cechDiff =
      (infinity a b lam n m ⊔ positive a b lam).comap (overlap a b lam).subtype := by
    ext w
    constructor
    · rintro ⟨⟨p, q⟩, rfl⟩
      rw [Sections.cechDiff_apply]
      change q.val - p.val ∈ infinity a b lam n m ⊔ positive a b lam
      exact Submodule.sub_mem _ (Submodule.mem_sup_left q.property)
        (Submodule.mem_sup_right p.property)
    · intro h
      obtain ⟨q, hq, p, hp, eq⟩ := Submodule.mem_sup.mp
        (show w.val ∈ infinity a b lam n m ⊔ positive a b lam from h)
      refine ⟨(-⟨p, hp⟩, ⟨q, hq⟩), ?_⟩
      rw [Sections.cechDiff_apply]
      apply Subtype.ext
      change q - -p = w.val
      rwa [sub_neg_eq_add]
  exact Submodule.quotEquivOfEq _ _ range

end Nodes

theorem finrank_H0_gluedLinesSections_eq_one_and_subsingleton_H1
    (k : Type u) [Field k] {s : ℕ} (a b lam : Fin s → kˣ) (ha : Function.Injective a) :
    Module.finrank k ↥(gluedLinesSections k a b lam ((s : ℤ) - 1) 0).H0 = 1 ∧
      Subsingleton (gluedLinesSections k a b lam ((s : ℤ) - 1) 0).H1 := by
  constructor
  · have := Nodes.rank_of_large a b lam ((s : ℤ) - 1) 0 ha (by omega)
    omega
  · have e := Nodes.H1 a b lam ((s : ℤ) - 1) 0
    have same := Nodes.sum_eq a b lam ha ((s : ℤ) - 1) 0 (by omega) (by omega)
    rw [same] at e
    have : Subsingleton (AlgebraicCurves.Cohomology.SubmoduleLayers.Layer
        (Nodes.overlap a b lam) (Nodes.overlap a b lam)) :=
      Submodule.Quotient.subsingleton_iff.mpr (eq_top_iff.mpr fun z _ => z.property)
    exact e.injective.subsingleton

end TwoChartCech

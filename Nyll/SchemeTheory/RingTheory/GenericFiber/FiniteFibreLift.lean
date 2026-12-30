/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Nyll.SchemeTheory.RingTheory.GenericFiber.FiniteFibreNakayama

/-! # Bounding the generic rank by a specialization -/

public section

namespace Algebra.FiniteFibre

variable {K A B : Type*} [Field K] [CommRing A] [CommRing B] [Algebra A B]
  [Algebra K A] [Algebra K B] [IsScalarTower K A B]

private theorem span_mod_ideal {J : Ideal A} {I : Type*} (w : I → B)
    (hw : Submodule.span K (Set.range fun i =>
      Ideal.Quotient.mkₐ K (J.map (algebraMap A B)) (w i)) = ⊤) :
    ⊤ ≤ Submodule.span A (Set.range w) ⊔ J • (⊤ : Submodule A B) := by
  let π := Ideal.Quotient.mkₐ K (J.map (algebraMap A B))
  let N := Submodule.span A (Set.range w)
  have hh : ⊤ ≤ (N.restrictScalars K).map π.toLinearMap := by
    rw [← hw]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨i, rfl⟩
    exact ⟨w i, Submodule.subset_span (Set.mem_range_self i), rfl⟩
  intro b _
  obtain ⟨c, hc, he⟩ := hh (Submodule.mem_top (x := π b))
  change π c = π b at he
  refine Submodule.mem_sup.mpr ⟨c, hc, b - c, ?_, by rw [add_comm, sub_add_cancel]⟩
  rw [Ideal.smul_top_eq_map]
  exact Ideal.Quotient.eq_zero_iff_mem.mp (show π (b - c) = 0 by rw [map_sub, he, sub_self])

/-- The rank of a finite torsion-free algebra is at most the dimension of any
finite special fibre. -/
theorem rank_le_quotient [IsDomain A] [Module.Finite A B] [Module.IsTorsionFree A B]
    {J : Ideal A} (hj : J ≠ ⊤) [Module.Finite K (B ⧸ J.map (algebraMap A B))] :
    Module.finrank A B ≤ Module.finrank K (B ⧸ J.map (algebraMap A B)) := by
  let I := J.map (algebraMap A B)
  let v := Module.finBasis K (B ⧸ I)
  choose w hw using fun i => Ideal.Quotient.mkₐ_surjective K I (v i)
  have he : (fun i => Ideal.Quotient.mkₐ K I (w i)) = v := funext hw
  have h := finrank_le_of_generators w hj (span_mod_ideal w (by rw [he, v.span_eq]))
  rwa [Fintype.card_fin] at h

end Algebra.FiniteFibre

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Divisors.ClassGroup.ClassGroup
public import Nyll.AlgebraicCurves.Cohomology.Adelic.Repartitions
public import Nyll.AlgebraicCurves.Places.Evaluation.Value
public import Nyll.AlgebraicCurves.Places.Orders.OrdEqFinset
public import Nyll.AlgebraicCurves.Places.Basic
public import Nyll.AlgebraicCurves.Places.ValuationRings.OverDVR
import Mathlib.RingTheory.Valuation.Basic

/-! # Approximation by functions with prescribed residues

A closed valuation bound follows from exact interpolation of the adic
distance. The cutoff at order one gives the requested residue values.
-/

@[expose] public section

open AlgebraicCurve

namespace AlgebraicCurves.Places.Proofs.Place_exists_forall_adicValuation_sub_le.AlgebraicCurve
namespace Place

variable {K F : Type*} [Field K] [Field F] [Algebra K F] (v : Place K F)

theorem wa_exists_separating_finset (T : Finset (Place K F)) :
    ∃ t : F, t ≠ 0 ∧ v.ord t = 1 ∧ ∀ w ∈ T, w ≠ v → w.ord t = -1 := by
  classical
  let orders (w : Place K F) : ℤ := if w = v then 1 else -1
  obtain ⟨f, nz, value⟩ := _root_.AlgebraicCurve.Place.exists_forall_ord_eq_finset
    (insert v T) orders
  refine ⟨f, nz, ?_, fun w hw ne => ?_⟩
  · simpa only [orders, ite_eq_left rfl] using value v (Finset.mem_insert_self v T)
  · exact (value w (Finset.mem_insert_of_mem hw)).trans (ite_eq_right ne)

end Place
end AlgebraicCurves.Places.Proofs.Place_exists_forall_adicValuation_sub_le.AlgebraicCurve

theorem _root_.AlgebraicCurve.Place.exists_forall_adicValuation_sub_le {K F : Type*} [Field K]
  [Field F] [Algebra K F]
    (T : Finset (AlgebraicCurve.Place K F)) (β : AlgebraicCurve.Place K F → F)
    (n : AlgebraicCurve.Place K F → ℤ) :
    ∃ f : F, ∀ v ∈ T, v.adicValuation (f - β v) ≤ WithZero.exp (n v) := by
  obtain ⟨f, distance⟩ := Place.exists_forall_adicValuation_sub_eq T β n
  exact ⟨f, fun v hv => (distance v hv).le⟩

theorem _root_.AlgebraicCurve.Place.exists_forall_mem_hasValue
    {K F : Type*} [Field K] [Field F] [Algebra K F]
    (E : Finset (Place K F)) (c : Place K F → Kˣ) :
    ∃ g : F, ∀ e ∈ E, e.HasValue g (c e) := by
  obtain ⟨f, near⟩ := Place.exists_forall_adicValuation_sub_le E
    (fun v => algebraMap K F (c v : K)) (fun _ => -1)
  refine ⟨f, fun v hv => (v.hasValue_iff_vanishesAt_sub _ _).mpr ?_⟩
  exact v.vanishes_iff_cutoff.mpr ((v.valuation_bound_iff _ 1).mp (near v hv))

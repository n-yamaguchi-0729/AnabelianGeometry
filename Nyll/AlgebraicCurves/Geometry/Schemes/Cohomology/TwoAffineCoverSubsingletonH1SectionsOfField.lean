/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.RingTheory.Finiteness.Nakayama
public import Nyll.SchemeTheory.Cohomology.Cech.TwoAffineOpenCover
public import Nyll.AlgebraicCurves.Cohomology.Cech.TwoChart.SectionsOf
public import Nyll.AlgebraicCurves.Cohomology.Cech.TwoChart.TwoAffineCoverCechSectionsOfBaseChangeEquiv

/-! # Vanishing of first cohomology detected on field fibres -/

public section

universe u
open CategoryTheory TensorProduct

namespace AlgebraicGeometry.Scheme.TwoAffineOpenCover

/-- Detect each difference at a maximal ideal containing its cyclic annihilator. -/
theorem subsingleton_of_field_tensors {A M : Type u} [CommRing A] [AddCommGroup M]
    [Module A M] [Module.Finite A M]
    (h : ∀ (K : Type u) [Field K] [Algebra A K], Subsingleton (K ⊗[A] M)) :
    Subsingleton M := by
  refine ⟨fun x y => sub_eq_zero.mp ?_⟩
  by_contra ne
  have proper : (Submodule.span A {x - y}).annihilator ≠ ⊤ := by
    intro h
    exact ne (Submodule.span_singleton_eq_bot.mp (Submodule.annihilator_eq_top_iff.mp h))
  obtain ⟨m, maximal, contains⟩ := Ideal.exists_le_maximal _ proper
  let : Field (A ⧸ m) := Ideal.Quotient.field m
  have := h (A ⧸ m)
  have surj : (⊤ : Submodule A M) ≤ m • ⊤ := by
    let e := TensorProduct.quotTensorEquivQuotSMul M m
    intro z _
    apply (Submodule.Quotient.mk_eq_zero _).mp
    exact e.symm.injective (Subsingleton.elim _ _)
  obtain ⟨a, ha, fixes⟩ := Submodule.exists_mem_and_smul_eq_self_of_fg_of_le_smul m
    (⊤ : Submodule A M) Module.Finite.fg_top surj
  have minus : 1 - a ∈ m := by
    apply contains
    rw [Submodule.mem_annihilator_span_singleton, sub_smul, one_smul,
      fixes _ Submodule.mem_top, sub_self]
  exact maximal.ne_top (m.eq_top_of_isUnit_mem
    (show (1 : A) ∈ m by simpa only [sub_add_cancel] using m.add_mem minus ha) isUnit_one)

theorem subsingleton_H1_sectionsOf_of_forall_field
    {A : Type u} [CommRing A] {X : Scheme.{u}} (π : X ⟶ Spec (.of A))
    (𝒱 : X.TwoAffineOpenCover) (F : X.Modules)
    (htriv : ∀ x : X, ∃ (V : X.Opens), x ∈ V ∧
      Nonempty ((Scheme.Modules.pullback V.ι).obj F ≅ SheafOfModules.unit V.toScheme.ringCatSheaf))
    (hfin : Module.Finite A (𝒱.sectionsOf π F).H1)
    (hfib : ∀ (K : Type u) [Field K] [Algebra A K],
      Subsingleton ((𝒱.pullback π K).sectionsOf (Limits.pullback.snd π
        (Scheme.TwoAffineOpenCover.specMap A K))
        ((Scheme.Modules.pullback (Limits.pullback.fst π (Scheme.TwoAffineOpenCover.specMap A
          K))).obj F)).H1) :
    Subsingleton (𝒱.sectionsOf π F).H1 := by
  refine subsingleton_of_field_tensors (A := A) fun K _ _ => ?_
  obtain ⟨⟨comparison⟩, _⟩ :=
    𝒱.exists_cech_sectionsOf_baseChange_equiv_of_locallyTrivial π F htriv K
  exact comparison.toEquiv.subsingleton_congr.mp (hfib K)

end AlgebraicGeometry.Scheme.TwoAffineOpenCover

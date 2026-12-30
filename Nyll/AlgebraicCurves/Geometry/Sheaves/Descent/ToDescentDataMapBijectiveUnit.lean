/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Geometry.Picard.Functor.Functor
public import Nyll.SchemeTheory.Modules.Sections.FiniteSectionsLocallyTrivial
import StacksFrontier.AlgebraicGeometry.Descent.FpqcHomSheafRefinement
import StacksFrontier.AlgebraicGeometry.CoherentOfFiniteType.Basis

/-! # Full faithfulness on quasicoherent modules along an fpqc morphism -/

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Bicategory

namespace AlgebraicGeometry.Scheme.Modules

theorem bijective_descentHom_of_quasicoherent
    {Y Y' : Scheme.{u}} (q : Y' ⟶ Y) [QuasiCompact q] [Flat q] [Surjective q]
    (M N : Y.Modules) [M.IsQuasicoherent] [N.IsQuasicoherent] :
    Function.Bijective
      ((((Scheme.Modules.pseudofunctor.{u}).comp Bicategory.Adj.forget₁).toDescentData
        (fun _ : Unit => q)).map : (M ⟶ N) → _) := by
  have cover : Presieve.ofArrows (fun _ : Unit => Y') (fun _ => q) ∈
      Scheme.fpqcPrecoverage Y := by
    have eq : Presieve.ofArrows (fun _ : Unit => Y') (fun _ => q) = Presieve.singleton q := by
      funext T f
      apply propext
      constructor
      · rintro ⟨i⟩
        exact ⟨⟩
      · rintro ⟨⟩
        exact ⟨()⟩
    rw [eq]
    exact q.singleton_mem_fpqcPrecoverage
  exact (Pseudofunctor.bijective_toDescentData_map_iff
    (F := modulePullbackPseudofunctor) (fun _ : Unit => q) M N).mpr
    (isSheafFor_presheafHom_fpqc M N (fun _ : Unit => q) cover)

theorem toDescentData_map_bijective_unit_of_flat_of_surjective
    {Y Y' : Scheme.{u}} (q : Y' ⟶ Y) [QuasiCompact q] [Flat q] [Surjective q] :
    Function.Bijective
      ((((Scheme.Modules.pseudofunctor.{u}).comp Bicategory.Adj.forget₁).toDescentData
        (fun _ : Unit => q)).map :
          (SheafOfModules.unit Y.ringCatSheaf ⟶ SheafOfModules.unit Y.ringCatSheaf) → _) := by
  have : (SheafOfModules.unit Y.ringCatSheaf : Y.Modules).IsQuasicoherent :=
    Stacks.AlgebraicGeometry.CoherentOfFiniteType.isQuasicoherent_unit (R := Y.ringCatSheaf)
  exact bijective_descentHom_of_quasicoherent q (SheafOfModules.unit Y.ringCatSheaf)
    (SheafOfModules.unit Y.ringCatSheaf)

end AlgebraicGeometry.Scheme.Modules

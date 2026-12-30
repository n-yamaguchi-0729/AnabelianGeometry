/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Models.Construction.Basic
public import Nyll.AlgebraicCurves.Places.Evaluation.Evaluation

public import Nyll.AlgebraicCurves.Places.Evaluation.Value
import Nyll.AlgebraicCurves.Models.Divisors.StalkModulusComparison
import Nyll.SchemeTheory.LocalGeometry.RationalPointStalk

/-! # Evaluation of a function regular at a rational point -/

@[expose] public section

open CategoryTheory AlgebraicGeometry NeronModelInfra

universe u v

namespace AlgebraicCurve.CurveModel

theorem valueOfStalk {K : Type u} [Field K] [IsAlgClosed K]
    {L : Type v} [Field L] [Algebra K L] (M : CurveModel K L)
    (p : {q : Spec (.of K) ⟶ M.C // q ≫ M.toBase = 𝟙 _})
    (s : M.C.presheaf.stalk (p.val (IsLocalRing.closedPoint K))) :
    (M.pointEquivPlace p).HasValue (M.ffEquiv.symm (algebraMap _ M.C.functionField s))
      (Scheme.stalkClosedPointTo p.val s) := by
  let x := pointEquivClosedPoint M.toBase p
  change M.C.presheaf.stalk x.val at s
  let a := Scheme.stalkClosedPointTo p.val s
  let b := stalkAlgebraMap M.toBase x.val a
  have hb : M.ffEquiv.symm (algebraMap _ M.C.functionField b) = algebraMap K L a := by
    have : Nonempty (⊤ : M.C.Opens) := ⟨⟨x.val, trivial⟩⟩
    rw [RingEquiv.symm_apply_eq, M.ffEquiv_algebraMap]
    exact M.C.algebraMap_germ_eq_germToFunctionField (U := ⊤) (x := x.val) trivial
      (M.toBase.affineCoefficients a)
  have vanishes : s - b ∈ IsLocalRing.maximalIdeal (M.C.presheaf.stalk x.val) := by
    have eq : Scheme.stalkClosedPointTo p.val b = a :=
      ConcreteCategory.congr_hom (Scheme.rationalPoint_stalkClosedPointTo_comp
        M.toBase p.val p.property) a
    have ker : RingHom.ker (Scheme.stalkClosedPointTo p.val).hom =
        IsLocalRing.maximalIdeal (M.C.presheaf.stalk x.val) :=
      Scheme.rationalPointStalkAlgHom_ker M.toBase p.val p.property
    rw [← ker]
    change (Scheme.stalkClosedPointTo p.val).hom (s - b) = 0
    erw [map_sub]
    exact sub_eq_zero.mpr eq.symm
  have mem : M.stalkValuationEquiv x (s - b) ∈
      IsLocalRing.maximalIdeal (M.placeOfPoint x).toValuationSubring := by
    rw [← M.stalkValuationEquiv_map_maximalIdeal x]
    exact Ideal.apply_mem_of_equiv_iff.mpr vanishes
  rw [Place.hasValue_iff_vanishesAt_sub]
  change (M.placeOfPoint x).VanishesAt
    (M.ffEquiv.symm (algebraMap _ M.C.functionField s) - algebraMap K L a)
  rw [← hb, ← map_sub, ← map_sub]
  exact ⟨(M.stalkValuationEquiv x (s - b)).property, mem⟩

theorem ffEquiv_symm_mem_and_evalAt_pointEquivPlace_eq_stalkClosedPointTo
    {K : Type u} [Field K] [IsAlgClosed K] {L : Type v} [Field L] [Algebra K L]
    (M : CurveModel K L) (pt : {q : Spec (CommRingCat.of K) ⟶ M.C // q ≫ M.toBase = 𝟙 _})
    (s : M.C.presheaf.stalk (pt.val.base (IsLocalRing.closedPoint K))) :
    ∃ h : M.ffEquiv.symm (algebraMap _ M.C.functionField s) ∈ (M.pointEquivPlace
      pt).toValuationSubring,
      IsLocalRing.residue (M.pointEquivPlace pt).toValuationSubring ⟨_, h⟩ =
        algebraMap K (M.pointEquivPlace pt).ResidueField
          ((Scheme.stalkClosedPointTo pt.val).hom s) ∧
      (M.pointEquivPlace pt).evalAt (M.ffEquiv.symm (algebraMap _ M.C.functionField s)) =
        (Scheme.stalkClosedPointTo pt.val).hom s := by
  have value := M.valueOfStalk pt s
  refine ⟨value.mem, value.residue_eq, ?_⟩
  rw [Place.evalAt_of_mem _ value.mem, value.residue_eq, Place.residueInv_algebraMap]

end AlgebraicCurve.CurveModel

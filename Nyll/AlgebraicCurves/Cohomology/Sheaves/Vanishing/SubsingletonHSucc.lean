/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Nyll.SchemeTheory.Cohomology.Cech.OrderedAffineCoverCech
public import Nyll.AlgebraicCurves.Cohomology.Sheaves.Complexes.KerDSuccLeRangeD

/-! # Affine acyclicity in positive degree -/

public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.OModulePresheaf

theorem subsingleton_HSucc_of_isQuasicoherent
    {R : Type u} [CommRing R] {V : Scheme.{u}} {π : V ⟶ Spec (.of R)} [IsAffine V] [IsSeparated π]
    (F : OModulePresheaf π) (hF : F.IsQuasicoherent) (K : V.OrderedAffineCover) (i : ℕ) :
    Subsingleton (F.HSucc K i) := by
  rw [Submodule.Quotient.subsingleton_iff, Submodule.eq_top_iff']
  exact fun z => F.ker_d_succ_le_range_d_of_isQuasicoherent hF K i z.property

end AlgebraicGeometry.OModulePresheaf

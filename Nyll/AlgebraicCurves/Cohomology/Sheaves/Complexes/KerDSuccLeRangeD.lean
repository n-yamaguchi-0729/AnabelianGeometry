/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.Cohomology.Cech.OrderedAffineCoverOfKerDSuccLeRangeD

/-! # Vanishing in positive degrees for an ordered affine cover of an affine scheme -/

public section

universe u

namespace AlgebraicGeometry.OModulePresheaf

open CategoryTheory

theorem ker_d_succ_le_range_d_of_isQuasicoherent
    {R : Type u} [CommRing R] {V : Scheme.{u}} {π : V ⟶ Spec (.of R)} [IsAffine V] [IsSeparated π]
    (F : OModulePresheaf π) (hF : F.IsQuasicoherent) (K : V.OrderedAffineCover) (i : ℕ) :
    LinearMap.ker (F.d K (i + 1)) ≤ LinearMap.range (F.d K i) := by
  intro z hz
  obtain ⟨w, hw⟩ := exists_primitive F K.toCoverOf hF (isAffineOpen_top V) i z
    (fun s => (F.d_apply K (i + 1) z s).symm.trans (congrFun (LinearMap.mem_ker.mp hz) s))
  exact ⟨w, funext fun s => (F.d_apply K i w s).trans (hw s)⟩

end AlgebraicGeometry.OModulePresheaf

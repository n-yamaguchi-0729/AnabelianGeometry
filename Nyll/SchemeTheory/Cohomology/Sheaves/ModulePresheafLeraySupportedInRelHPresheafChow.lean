/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.Noetherian
public import Nyll.SchemeTheory.ProjectiveSpace.Cover
public import Nyll.SchemeTheory.Cohomology.Sheaves.OModulePresheafLerayBicomplex
public import Nyll.SchemeTheory.Cohomology.Cech.OrderedAffineCoverOfKerDSuccLeRangeD
public import Nyll.SchemeTheory.Cohomology.Sheaves.OModulePresheafLerayDoubleComplex

import Nyll.SchemeTheory.Cohomology.Sheaves.ChowRestriction

/-! # Higher relative cohomology vanishes over the affine locus -/

@[expose] public section

universe u

open CategoryTheory TopologicalSpace

namespace AlgebraicGeometry.OModulePresheaf

namespace Leray

/-- Any morphism with affine preimage on a given affine chart has no higher relative
cohomology there, with respect to any ordered affine cover of the source. -/
theorem subsingleton_relH_of_affine_preimage
    {R : Type u} [CommRing R] {V Z : Scheme.{u}} (p : V ⟶ Z) (π : Z ⟶ Spec (.of R))
    [IsSeparated π] [IsSeparated (p ≫ π)] (K : V.OrderedAffineCover) {W : Z.Opens}
    (hW : IsAffineOpen W) (hp : IsAffineOpen (p ⁻¹ᵁ W)) (q : ℕ) :
    Subsingleton ((relHPresheaf p π K (q + 1)).obj W) := by
  let := Scheme.OrderedAffineCoverOf.moduleSections (p ≫ π)
  let C := restrictToPreimage p π K hW
  obtain ⟨e⟩ := (nonempty_relHPresheaf_obj_equiv_of_isAffineOpen p π K hW).2 q
  have vanish (z : C.HSucc (p ≫ π) q) : z = 0 := by
    refine Quotient.inductionOn z fun x => (Submodule.Quotient.mk_eq_zero _).mpr ?_
    exact C.ker_d_succ_le_range_d_of_isAffineOpen (p ≫ π) hp q x.property
  exact ⟨fun x y => e.injective ((vanish (e x)).trans (vanish (e y)).symm)⟩

attribute [local instance] MvPolynomial.gradedAlgebra in
theorem supportedIn_relHPresheaf_chow {R : Type u}
    [CommRing R]
    {Z : Scheme.{u}} (πZ : Z ⟶ Spec (.of R)) [IsSeparated πZ] (D : ChowDatumProj πZ) (b : ℕ) (hb :
      1 ≤ b) :
    (OModulePresheaf.Leray.relHPresheaf D.p πZ (ProjSpace.stdCoverPullback D.ιN) b).SupportedIn
      ⟨(D.U : Set Z)ᶜ, D.U.isOpen.isClosed_compl⟩ := by
  cases b with
  | zero => exact False.elim (Nat.not_succ_le_zero 0 hb)
  | succ q =>
    intro W h
    have inside : W.val ≤ D.U :=
      Set.disjoint_compl_left_iff_subset.mp (Set.disjoint_iff_inter_eq_empty.mpr h).symm
    have := D.isIso_restrict inside
    have : IsAffine W.val.toScheme := W.property
    exact subsingleton_relH_of_affine_preimage D.p πZ _ W.property (IsAffine.of_isIso
      (D.p ∣_ W.val)) q

end Leray

end AlgebraicGeometry.OModulePresheaf

attribute [-instance] DoubleComplex.instModuleE₂I DoubleComplex.Bounded.modR
  DoubleComplex.instModuleE₂II DoubleComplex.instAddCommGroupE₂II DoubleComplex.Bounded.abGrp
  DoubleComplex.instAddCommGroupE₂I
attribute [-simp] DoubleComplex.Bounded.mk.injEq DoubleComplex.Bounded.mk.sizeOf_spec
  DoubleComplex.Convergence.mk.injEq DoubleComplex.Convergence.mk.sizeOf_spec
  DoubleComplex.SubQuot.mk.sizeOf_spec DoubleComplex.SubQuot.mk.injEq

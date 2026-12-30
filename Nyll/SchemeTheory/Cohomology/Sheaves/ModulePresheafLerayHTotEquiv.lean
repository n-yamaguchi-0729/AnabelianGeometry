/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.Cohomology.Sheaves.OModulePresheafLerayDoubleComplex
public import Nyll.SchemeTheory.Cohomology.Cech.OrderedAffineCoverOfKerDSuccLeRangeD
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Nyll.SchemeTheory.Cohomology.Sheaves.DoubleComplex
import Nyll.SchemeTheory.HomologicalAlgebra.DoubleComplexHTotEquivMkEqMkSingle

import Mathlib.Tactic.Choose
import StacksFrontier.Topology.Sheaves.Cohomology.CechKunneth.Kunneth
import StacksFrontier.AlgebraicGeometry.CartierComplementDense.Basic

/-! # Exactness of the horizontal rows of the Leray complex -/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite

universe u

open Stacks.AlgebraicGeometry.CartierComplementDense (res_trans)

namespace AlgebraicGeometry.OModulePresheaf.Leray

section

variable {R : Type u} [CommRing R] {V' Z : Scheme.{u}}
variable (p : V' ⟶ Z) (πZ : Z ⟶ Spec (.of R)) [IsSeparated πZ] [IsSeparated (p ≫ πZ)]
variable (K : Z.OrderedAffineCover) (K' : V'.OrderedAffineCover)

/-- The product of all row charts in bidegree (a,b). -/
private def rows (a b : ℕ) :
    let := Scheme.OrderedAffineCoverOf.moduleSections (p ≫ πZ)
    biC p πZ K K' a b ≃ₗ[R] ∀ τ : K'.Idx b, (rowCoverOf p πZ K K' τ).cochain a :=
  let := Scheme.OrderedAffineCoverOf.moduleSections (p ≫ πZ)
  (biC_uncurry' p πZ K K' a b).trans (LinearEquiv.piCongrRight fun τ : K'.Idx b =>
    chartEquiv (p ≫ πZ) (rowCoverOf p πZ K K' τ)
      (fun q σ => biOpen p K K' q b σ τ) (fun _ => inter_row p K (K'.inter τ)) a)

private theorem rows_d (a b : ℕ) (x : biC p πZ K K' a b) (τ : K'.Idx b) :
    let := Scheme.OrderedAffineCoverOf.moduleSections (p ≫ πZ)
    rows p πZ K K' (a + 1) b ((LerayDblCpx p πZ K K').dH a b x) τ =
      (rowCoverOf p πZ K K' τ).d (p ≫ πZ) a (rows p πZ K K' a b x τ) :=
  chartEquiv_d (p ≫ πZ) (rowCoverOf p πZ K K' τ)
    (fun q σ => biOpen p K K' q b σ τ) (fun _ => inter_row p K (K'.inter τ)) a
    (fun σ j => inf_le_inf_left _ ((Opens.map p.base).monotone
      (CechCochains.inter_le_omit K.U σ.val j)))
    (fun σ => x (σ, τ)) (fun σ => dH p πZ K K' a b x (σ, τ))
    (fun σ => dH_apply' p πZ K K' a b x (σ, τ))

private theorem rows_aug (b : ℕ) (x : (unit (p ≫ πZ)).cochain K' b) (τ : K'.Idx b) :
    let := Scheme.OrderedAffineCoverOf.moduleSections (p ≫ πZ)
    rows p πZ K K' 0 b (biAug p πZ K K' b x) τ =
      (rowCoverOf p πZ K K' τ).aug (p ≫ πZ) (x τ) := by
  funext σ
  exact res_trans
    (inf_le_left : biOpen p K K' 0 b σ τ ≤ K'.inter τ)
    (inter_row p K (K'.inter τ) σ).le (x τ)

end

/-- The augmented Leray rows are exact by comparison with the induced affine covers. -/
theorem rows_exact
    {R : Type u} [CommRing R] {V' Z : Scheme.{u}} (p : V' ⟶ Z) (πZ : Z ⟶ Spec (.of R))
    [IsSeparated πZ] [IsSeparated (p ≫ πZ)] (K : Z.OrderedAffineCover) (K' :
      V'.OrderedAffineCover) :
    (∀ a b : ℕ, LinearMap.ker ((OModulePresheaf.Leray.LerayDblCpx p πZ K K').dH (a + 1) b)
        ≤ LinearMap.range ((OModulePresheaf.Leray.LerayDblCpx p πZ K K').dH a b)) ∧
      (∀ b : ℕ, LinearMap.ker ((OModulePresheaf.Leray.LerayDblCpx p πZ K K').dH 0 b)
        = LinearMap.range (OModulePresheaf.Leray.biAug p πZ K K' b)) ∧
      ∀ b : ℕ, Function.Injective (OModulePresheaf.Leray.biAug p πZ K K' b) := by
  let := Scheme.OrderedAffineCoverOf.moduleSections (p ≫ πZ)
  refine ⟨?_, ?_, ?_⟩
  · intro a b x hx
    have lift (τ : K'.Idx b) : rows p πZ K K' (a + 1) b x τ ∈
        LinearMap.range ((rowCoverOf p πZ K K' τ).d (p ≫ πZ) a) := by
      apply (rowCoverOf p πZ K K' τ).ker_d_succ_le_range_d_of_isAffineOpen (p ≫ πZ)
        (Stacks.Cech.inter_isAffineOpen (p ≫ πZ) K'.U K'.isAffineOpen τ.val) a
      erw [LinearMap.mem_ker, ← rows_d, LinearMap.mem_ker.mp hx, map_zero]; rfl
    choose y hy using (fun τ => LinearMap.mem_range.mp (lift τ))
    obtain ⟨w, hw⟩ := (rows p πZ K K' a b).surjective y
    refine ⟨w, (rows p πZ K K' (a + 1) b).injective ?_⟩
    funext τ
    rw [rows_d, hw]
    exact hy τ
  · intro b
    let L := fun τ : K'.Idx b => rowCoverOf p πZ K K' τ
    have middle := Stacks.CechKunneth.exact_pi (fun τ => (L τ).aug (p ≫ πZ))
      (fun τ => (L τ).d (p ≫ πZ) 0)
      (fun τ => LinearMap.exact_iff.mpr ((L τ).ker_d_zero_eq_range_aug (p ≫ πZ)))
    ext x
    rw [LinearMap.mem_ker]
    constructor
    · intro h
      obtain ⟨y, hy⟩ := (middle (rows p πZ K K' 0 b x)).mp (by
        funext τ
        exact (rows_d p πZ K K' 0 b x τ).symm.trans
          (congrFun ((congrArg (rows p πZ K K' 1 b) h).trans (map_zero _)) τ))
      refine ⟨y, (rows p πZ K K' 0 b).injective ?_⟩
      funext τ
      exact (rows_aug p πZ K K' b y τ).trans (congrFun hy τ)
    · rintro ⟨y, rfl⟩
      apply (rows p πZ K K' 1 b).injective
      erw [map_zero]
      funext τ
      rw [rows_d, rows_aug]
      apply LinearMap.mem_ker.mp
      rw [Scheme.OrderedAffineCoverOf.ker_d_zero_eq_range_aug]
      exact LinearMap.mem_range_self _ _
  · intro b x y eq
    funext τ
    apply (rowCoverOf p πZ K K' τ).aug_injective (p ≫ πZ)
    rw [← rows_aug p πZ K K' b x τ, ← rows_aug p πZ K K' b y τ, eq]

theorem nonempty_HTot_equiv
    {R : Type u} [CommRing R] {V' Z : Scheme.{u}} (p : V' ⟶ Z) (πZ : Z ⟶ Spec (.of R))
    [IsSeparated πZ] [IsSeparated (p ≫ πZ)] (K : Z.OrderedAffineCover) (K' :
      V'.OrderedAffineCover) :
    Nonempty (DoubleComplex.HTot (OModulePresheaf.Leray.LerayDblCpx p πZ K K') 0
        ≃ₗ[R] (OModulePresheaf.unit (p ≫ πZ)).H0 K') ∧
      ∀ n : ℕ, Nonempty (DoubleComplex.HTot (OModulePresheaf.Leray.LerayDblCpx p πZ K K') (n + 1)
        ≃ₗ[R] (OModulePresheaf.unit (p ≫ πZ)).HSucc K' n) := by
  obtain ⟨higher, start, mono⟩ := rows_exact p πZ K K'
  let F := unit (p ≫ πZ)
  have comparison := DoubleComplex.exists_HTot_equiv_mk_eq_mk_single_of_rows_exact_of_augmentation
    (LerayDblCpx p πZ K K') (F.cochain K') (F.d K') (biAug p πZ K K')
    mono (dV_comp_biAug p πZ K K') start higher
  exact ⟨⟨comparison.1.choose.symm⟩, fun q => ⟨(comparison.2 q).choose.symm⟩⟩

end AlgebraicGeometry.OModulePresheaf.Leray

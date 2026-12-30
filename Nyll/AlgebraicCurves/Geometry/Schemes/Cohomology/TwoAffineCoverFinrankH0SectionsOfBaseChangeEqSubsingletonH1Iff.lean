/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import Mathlib.RingTheory.Flat.Equalizer
import Mathlib.LinearAlgebra.TensorProduct.Quotient
public import Mathlib.Util.WithWeakNamespace
public import Nyll.SchemeTheory.Cohomology.Cech.TwoAffineOpenCover
public import Nyll.AlgebraicCurves.Cohomology.Cech.TwoChart.SectionsOf
public import Nyll.AlgebraicCurves.Geometry.Schemes.Cohomology.TwoAffineCoverSectionsOfBaseChangeEquiv
public import Nyll.SchemeTheory.Cohomology.Cech.TwoChartCech

/-!
# Ranks and vanishing of two-chart cohomology after a field extension

The base-change equivalences of sections on two affine charts and their overlap
identify zeroth-cohomology rank and the vanishing of first cohomology across a field extension.
-/

public section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TensorProduct

namespace TwoChartCech

/-- Tensoring the kernel and cokernel of a two-chart differential gives the cohomology
of the scalar-extended differential, after transporting its three section modules. -/
theorem nonempty_kernel_cokernelEquiv_of_fieldBaseChange
    {k : Type u} [Field k] {k' : Type u} [Field k'] [Algebra k k']
    {P0 P1 P01 : Type u} [AddCommGroup P0] [Module k P0] [AddCommGroup P1] [Module k P1]
        [AddCommGroup P01] [Module k P01]
    (r0 : P0 →ₗ[k] P01) (r1 : P1 →ₗ[k] P01)
    {Q0 Q1 Q01 : Type u} [AddCommGroup Q0] [Module k' Q0] [AddCommGroup Q1] [Module k' Q1]
        [AddCommGroup Q01] [Module k' Q01]
    (s0 : Q0 →ₗ[k'] Q01) (s1 : Q1 →ₗ[k'] Q01)
    (e0 : k' ⊗[k] P0 ≃ₗ[k'] Q0) (e1 : k' ⊗[k] P1 ≃ₗ[k'] Q1) (e01 : k' ⊗[k] P01 ≃ₗ[k'] Q01)
    (h0 : ∀ x, e01 ((r0.baseChange k') x) = s0 (e0 x)) (h1 : ∀ x, e01 ((r1.baseChange k') x) =
        s1 (e1 x)) :
    Nonempty (k' ⊗[k] LinearMap.ker ((-r0).coprod r1) ≃ₗ[k'] LinearMap.ker ((-s0).coprod s1)) ∧
      Nonempty (k' ⊗[k] (P01 ⧸ LinearMap.range ((-r0).coprod r1)) ≃ₗ[k']
        Q01 ⧸ LinearMap.range ((-s0).coprod s1)) := by
  let d := (-r0).coprod r1
  let D := (-s0).coprod s1
  let E := (TensorProduct.prodRight k k' k' P0 P1).trans (e0.prodCongr e1)
  have comm : e01.toLinearMap ∘ₗ d.baseChange k' = D ∘ₗ E.toLinearMap := by
    let : Module k Q01 := Module.compHom Q01 (algebraMap k k')
    have : IsScalarTower k k' Q01 := IsScalarTower.of_compHom k k' Q01
    apply TensorProduct.AlgebraTensorModule.ext
    rintro a ⟨p, q⟩
    have hp := h0 (a ⊗ₜ[k] p)
    have hq := h1 (a ⊗ₜ[k] q)
    rw [LinearMap.baseChange_tmul] at hp hq
    simp only [d, D, E, LinearMap.comp_apply,
      LinearEquiv.coe_toLinearMap, LinearMap.baseChange_tmul,
      LinearMap.coprod_apply, LinearMap.neg_apply, TensorProduct.tmul_add, TensorProduct.tmul_neg,
      map_add, map_neg, LinearEquiv.trans_apply, TensorProduct.prodRight_tmul,
      LinearEquiv.prodCongr_apply, hp, hq]
  have kernel : (LinearMap.ker (d.baseChange k')).map E.toLinearMap = LinearMap.ker D := by
    rw [Submodule.map_equiv_eq_comap_symm, ← LinearMap.ker_comp, ← LinearEquiv.ker_comp e01]
    apply congrArg LinearMap.ker
    apply LinearMap.ext
    intro y
    exact (LinearMap.congr_fun comm (E.symm y)).trans (congrArg D (E.apply_symm_apply y))
  have image : (LinearMap.range (d.baseChange k')).map e01.toLinearMap = LinearMap.range D := by
    rw [← LinearMap.range_comp, comm]
    exact LinearMap.range_comp_of_range_eq_top _ E.range
  have imageTensor : LinearMap.range ((LinearMap.range d).subtype.baseChange k') =
      LinearMap.range (d.baseChange k') := by
    have onto := LinearMap.baseChange_surjective k' d.surjective_rangeRestrict
    rw [← LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr onto),
      ← LinearMap.baseChange_comp, LinearMap.subtype_comp_rangeRestrict]
  let quotient := TensorProduct.AlgebraTensorModule.tensorQuotientEquiv (R := k)
    k' k k' (LinearMap.range d)
  refine ⟨⟨(LinearMap.tensorKerEquiv k' k' d).trans (E.ofSubmodules _ _ kernel)⟩, ⟨?_⟩⟩
  exact quotient.trans ((Submodule.quotEquivOfEq _ _ imageTensor).trans
    (Submodule.Quotient.equiv _ _ e01 image))

end TwoChartCech

namespace AlgebraicGeometry.Scheme.TwoAffineOpenCover

/-- Local triviality identifies scalar extension of the two-chart cohomology with the
cohomology of the pulled-back sections. -/
theorem nonempty_sectionsOf_cohomologyBaseChange
    {k : Type u} [Field k] {X : Scheme.{u}} (x : X ⟶ Spec (CommRingCat.of k))
    (𝒱 : X.TwoAffineOpenCover) (M : X.Modules)
    (hM : ∀ p : X, ∃ U : X.Opens, p ∈ U ∧
      Nonempty ((Scheme.Modules.pullback U.ι).obj M ≅ SheafOfModules.unit U.toScheme.ringCatSheaf))
    (K : Type u) [Field K] [Algebra k K] :
    let g := Scheme.TwoAffineOpenCover.specMap k K
    let M' := (Scheme.Modules.pullback (pullback.fst x g)).obj M
    let S := 𝒱.sectionsOf x M
    let S' := (𝒱.pullback x K).sectionsOf (pullback.snd x g) M'
    Nonempty (K ⊗[k] S.H0 ≃ₗ[K] S'.H0) ∧ Nonempty (K ⊗[k] S.H1 ≃ₗ[K] S'.H1) := by
  obtain ⟨e0, e1, e01, h0, h1, -, -, -⟩ :=
    exists_sectionsOf_baseChange_equiv_of_locallyTrivial 𝒱 x M hM K
  exact TwoChartCech.nonempty_kernel_cokernelEquiv_of_fieldBaseChange _ _ _ _ e0 e1 e01 h0 h1

end AlgebraicGeometry.Scheme.TwoAffineOpenCover

section ProofImplementation

namespace AlgebraicCurves.Geometry.Schemes.Proofs
namespace Scheme_TwoAffineOpenCover_finrank_H0_sectionsOf_baseChange_eq_and_subsingleton_H1_iff
namespace CechFieldBCSketch

variable {k : Type u} [Field k] {k' : Type u} [Field k'] [Algebra k k']

theorem main
    {P0 P1 P01 : Type u} [AddCommGroup P0] [Module k P0] [AddCommGroup P1] [Module k P1]
        [AddCommGroup P01] [Module k P01]
    (r0 : P0 →ₗ[k] P01) (r1 : P1 →ₗ[k] P01)
    {Q0 Q1 Q01 : Type u} [AddCommGroup Q0] [Module k' Q0] [AddCommGroup Q1] [Module k' Q1]
        [AddCommGroup Q01] [Module k' Q01]
    (s0 : Q0 →ₗ[k'] Q01) (s1 : Q1 →ₗ[k'] Q01)
    (e0 : k' ⊗[k] P0 ≃ₗ[k'] Q0) (e1 : k' ⊗[k] P1 ≃ₗ[k'] Q1) (e01 : k' ⊗[k] P01 ≃ₗ[k'] Q01)
    (h0 : ∀ x, e01 ((r0.baseChange k') x) = s0 (e0 x)) (h1 : ∀ x, e01 ((r1.baseChange k') x) =
        s1 (e1 x)) :
    Module.finrank k' (LinearMap.ker ((-s0).coprod s1)) = Module.finrank k (LinearMap.ker
        ((-r0).coprod r1)) ∧
      (Subsingleton (Q01 ⧸ LinearMap.range ((-s0).coprod s1)) ↔ Subsingleton (P01 ⧸
          LinearMap.range ((-r0).coprod r1))) := by
  obtain ⟨⟨kerEquiv⟩, ⟨cokerEquiv⟩⟩ :=
    TwoChartCech.nonempty_kernel_cokernelEquiv_of_fieldBaseChange r0 r1 s0 s1 e0 e1 e01 h0 h1
  exact ⟨kerEquiv.finrank_eq.symm.trans Module.finrank_baseChange,
    cokerEquiv.toEquiv.subsingleton_congr.symm.trans
      (Module.FaithfullyFlat.subsingleton_tensorProduct_iff_right k k')⟩

end CechFieldBCSketch

open CechFieldBCSketch in
with_weak_namespace _root_.AlgebraicGeometry.Scheme.TwoAffineOpenCover
theorem finrank_H0_sectionsOf_baseChange_eq_and_subsingleton_H1_iff
    {k : Type u} [Field k] {X : Scheme.{u}} (x : X ⟶ Spec (CommRingCat.of k)) (𝒱 :
        X.TwoAffineOpenCover)
    (M : X.Modules)
    (hM : ∀ p : X, ∃ U : X.Opens, p ∈ U ∧
      Nonempty ((Scheme.Modules.pullback U.ι).obj M ≅ SheafOfModules.unit U.toScheme.ringCatSheaf))
    (k' : Type u) [Field k'] [Algebra k k'] :
    Module.finrank k'
        ((𝒱.pullback x k').sectionsOf (pullback.snd x (Scheme.TwoAffineOpenCover.specMap k k'))
          ((Scheme.Modules.pullback (pullback.fst x (Scheme.TwoAffineOpenCover.specMap k
              k'))).obj M)).H0 =
      Module.finrank k (𝒱.sectionsOf x M).H0 ∧
    (Subsingleton ((𝒱.pullback x k').sectionsOf (pullback.snd x
        (Scheme.TwoAffineOpenCover.specMap k k'))
          ((Scheme.Modules.pullback (pullback.fst x (Scheme.TwoAffineOpenCover.specMap k
              k'))).obj M)).H1 ↔
      Subsingleton (𝒱.sectionsOf x M).H1) := by
  obtain ⟨⟨kerEquiv⟩, ⟨cokerEquiv⟩⟩ := nonempty_sectionsOf_cohomologyBaseChange x 𝒱 M hM k'
  exact ⟨kerEquiv.finrank_eq.symm.trans Module.finrank_baseChange,
    cokerEquiv.toEquiv.subsingleton_congr.symm.trans
      (Module.FaithfullyFlat.subsingleton_tensorProduct_iff_right k k')⟩
end Scheme_TwoAffineOpenCover_finrank_H0_sectionsOf_baseChange_eq_and_subsingleton_H1_iff
end AlgebraicCurves.Geometry.Schemes.Proofs
end ProofImplementation

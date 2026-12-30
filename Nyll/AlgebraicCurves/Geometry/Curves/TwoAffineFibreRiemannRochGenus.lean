/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Geometry.Curves.SmoothProperCurveBase
public import Nyll.AlgebraicCurves.Models.EqGenusFFEllSubEllEq
public import Nyll.AlgebraicCurves.Geometry.AlgEquivFunctionFieldIso
public import Nyll.AlgebraicCurves.Cohomology.RiemannRoch.Genus.GenusFFEqAlgEquiv
public import Nyll.AlgebraicCurves.Cohomology.Cech.TwoChart.TwoAffineCoverFinrankCechDiffBaseChange
import Nyll.AlgebraicCurves.Geometry.Schemes.Cohomology.TwoAffineCoverFiniteH0H1StructureSheaf
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Nyll.SchemeTheory.Cohomology.Cech.TwoAffineOpenCover
import StacksFrontier.AlgebraicGeometry.BaseAdicFiltration.Basic
import Nyll.AlgebraicCurves.Cohomology.Cech.BaseChange.TwoChartCechMumfordBijectiveKerMapBaseChange
public import Mathlib.RingTheory.Spectrum.Prime.FreeLocus
public import Mathlib.Topology.LocallyConstant.Basic
import StacksFrontier.RingTheory.Flat.Prod

/-! # Geometric genus as the cokernel rank of a finite presentation -/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicCurve

universe u

namespace AlgebraicGeometry.SmoothProperCurve


open scoped TensorProduct

/-- The kernel dimension fixes the rank of the relations in Mumford's finite presentation. -/
private theorem commonCokerRank {R A B : Type u} [CommRing R] [IsNoetherianRing R]
    (constant : ∀ r : PrimeSpectrum R → ℕ, IsLocallyConstant r → ∃ n, ∀ p, r p = n)
    [AddCommGroup A] [AddCommGroup B] [Module R A] [Module R B]
    [Module.Flat R A] [Module.Flat R B] (d : A →ₗ[R] B)
    [Module.Finite R (LinearMap.ker d)] [Module.Finite R (B ⧸ LinearMap.range d)] :
    ∃ n : ℕ, ∀ (K : Type u) [Field K] [Algebra R K],
      Module.finrank K (LinearMap.ker (d.baseChange K)) = 1 →
      Module.finrank K ((K ⊗[R] B) ⧸ LinearMap.range (d.baseChange K)) = n := by
  have := TwoChartCech.Mumford.finite_K0 d
  have := TwoChartCech.Mumford.flat_K0 d
  have : Module.FinitePresentation R (TwoChartCech.Mumford.K0 d) :=
    Module.finitePresentation_of_finite R _
  obtain ⟨m, hm⟩ := constant (Module.rankAtStalk (R := R) (TwoChartCech.Mumford.K0 d))
    Module.isLocallyConstant_rankAtStalk
  refine ⟨Module.finrank R (Fin (TwoChartCech.Mumford.rank d) → R) + 1 - m, ?_⟩
  intro K _ _ one
  have : Nontrivial R := (algebraMap R K).domain_nontrivial
  let t := (TwoChartCech.Mumford.dK d).baseChange K
  have ker := LinearEquiv.ofBijective _ (TwoChartCech.Mumford.bijective_kerMapBaseChange d K)
  have coker := LinearEquiv.ofBijective _ (TwoChartCech.Mumford.bijective_cokerMapBaseChange d K)
  have hk : Module.finrank K t.ker = 1 := ker.finrank_eq.trans one
  have src := LinearMap.finrank_range_add_finrank_ker t
  have dst := Submodule.finrank_quotient_add_finrank t.range
  have dim := Module.rankAtStalk_baseChange (R := R) (M := TwoChartCech.Mumford.K0 d)
    (IsLocalRing.closedPoint K)
  rw [Module.rankAtStalk_eq_finrank_of_free, hm] at dim
  change Module.finrank K (K ⊗[R] ↥(TwoChartCech.Mumford.K0 d)) = _ at dim
  rw [hk, dim] at src
  rw [Module.finrank_baseChange] at dst
  rw [← coker.finrank_eq]
  change Module.finrank K (_ ⧸ t.range) = _
  omega

theorem rr_genus_of_iso {k : Type u} [Field k] [IsAlgClosed k] {Y : Scheme.{u}}
    [IsIntegral Y] (q : Y ⟶ Spec (.of k))
    {L : Type u} [Field L] [Algebra k L] (M : CurveModel k L) (e : M.C ≅ Y)
    (base : e.hom ≫ q = M.toBase) {D₀ : Divisor k L} {n : ℕ}
    (rr : ∀ D : Divisor k L, (ell D : ℤ) - ell (D₀ - D) = Divisor.degree D + 1 - n) :
    let _ := (baseToFunctionField q).toAlgebra
    n = genusFF k Y.functionField := by
  intro A
  let _ := M.functionFieldAlgebra
  obtain ⟨φ⟩ := nonempty_algEquiv_functionField_of_iso M.toBase q e base
  exact (M.eq_genusFF_of_forall_ell_sub_ell_eq rr).trans
    (genusFF_eq_of_algEquiv (M.ffAlgEquiv.trans φ))

theorem genus_of_constant_ranks
    (R : Type u) [CommRing R] [IsNoetherianRing R]
    (constant : ∀ r : PrimeSpectrum R → ℕ, IsLocallyConstant r → ∃ n, ∀ p, r p = n)
    {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of R)) [IsProper c]
    [SmoothOfRelativeDimension 1 c] [GeometricallyIntegral c] (𝒱 : C.TwoAffineOpenCover) :
    ∃ g : ℕ, ∀ (k : Type u) [Field k] [IsAlgClosed k] (s : Spec (CommRingCat.of k) ⟶ Spec
        (CommRingCat.of R))
      (L : Type u) [Field L] [Algebra k L] (M : CurveModel k L) (e : M.C ≅ pullback c s)
      (_ : e.hom ≫ pullback.snd c s = M.toBase) (Kc : Divisor k L) (g' : ℕ),
      (∀ D : Divisor k L, (ell D : ℤ) - ell (Kc - D) = Divisor.degree D + 1 - g') → g' = g := by
  have : Smooth c := SmoothOfRelativeDimension.smooth 1 c
  have : Module.Flat R (𝒱.cover c).A0 :=
    Stacks.BaseAdicFiltration.flat_sections_of_flat c ⟨_, 𝒱.isAffineOpen_U0⟩
  have : Module.Flat R (𝒱.cover c).A1 :=
    Stacks.BaseAdicFiltration.flat_sections_of_flat c ⟨_, 𝒱.isAffineOpen_U1⟩
  have : Module.Flat R (𝒱.cover c).A01 :=
    Stacks.BaseAdicFiltration.flat_sections_of_flat c ⟨_, 𝒱.isAffineOpen_inf⟩
  have : Module.Flat R ((𝒱.structureSheafSections c).M0 × (𝒱.structureSheafSections c).M1) :=
    Module.Flat.prod
  have : Module.Flat R (𝒱.structureSheafSections c).M01 := inferInstance
  obtain ⟨finKer, finCoker⟩ := 𝒱.finite_H0_H1_structureSheaf c
  obtain ⟨n, rank⟩ := commonCokerRank constant (𝒱.structureSheafSections c).cechDiff
  refine ⟨n, ?_⟩
  intro k _ _ s L _ _ M e base D₀ g rr
  obtain ⟨a, rfl⟩ : ∃ a : CommRingCat.of R ⟶ CommRingCat.of k, Spec.map a = s :=
    ⟨Spec.preimage s, Spec.map_preimage s⟩
  let _ := a.hom.toAlgebra
  obtain ⟨-, one, genus⟩ := 𝒱.finrank_cechDiff_baseChange_of_isAlgClosed c k
  exact (rr_genus_of_iso (pullback.snd c (Spec.map a)) M e base rr).trans
    (genus.symm.trans (rank k one))

theorem exists_genus_forall_geometricFibre_riemannRoch_imp_eq_of_twoAffineOpenCover
    (R : Type u) [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of R)) [IsProper c]
    [SmoothOfRelativeDimension 1 c] [GeometricallyIntegral c] (𝒱 : C.TwoAffineOpenCover) :
    ∃ g : ℕ, ∀ (k : Type u) [Field k] [IsAlgClosed k] (s : Spec (CommRingCat.of k) ⟶ Spec
        (CommRingCat.of R))
      (L : Type u) [Field L] [Algebra k L] (M : CurveModel k L) (e : M.C ≅ pullback c s)
      (_ : e.hom ≫ pullback.snd c s = M.toBase) (Kc : Divisor k L) (g' : ℕ),
      (∀ D : Divisor k L, (ell D : ℤ) - ell (Kc - D) = Divisor.degree D + 1 - g') → g' = g := by
  refine genus_of_constant_ranks R ?_ c 𝒱
  intro r hr
  refine ⟨r (IsLocalRing.closedPoint R), fun p => ?_⟩
  exact (IsLocalRing.specializes_closedPoint p).mem_open
    (IsLocallyConstant.iff_isOpen_fiber.mp hr (r (IsLocalRing.closedPoint R))) rfl

end AlgebraicGeometry.SmoothProperCurve

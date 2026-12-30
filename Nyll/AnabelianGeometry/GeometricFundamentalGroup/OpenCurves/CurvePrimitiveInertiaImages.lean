/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.GeometricFundamentalGroup.OpenCurves.CurveInertiaFreeBasis
public import Nyll.AnabelianGeometry.CuspidalInertia.PrimitiveInertiaImageComparison

/-!
# A detected primary boundary line is the entire original inertia image

The target primitive generator is constructed from the actual curve and its original maximal
pro-p quotient. The existing primitive-line theorem then turns the nontrivial intersection
supplied by retained-cover tests into equality. No primitive or saturation hypothesis on
target inertia is assumed.
-/

public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale AlgebraicCurve
open SchemeTheory EtaleFundamentalGroups.Inertia
open AnabelianGeometry.WeightFiltration
open ProCGroups ProCGroups.ProC ProCGroups.FreeProC ProCGroups.Abelian

namespace AnabelianGeometry.GeometricFundamentalGroup

/-- An actual marked free generator remains nonidentity in the original abelianization. -/
theorem actualFreeProPAbelian_basis_ne_one
    {p : ℕ} [Fact p.Prime]
    {P : Type 1} [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
    [CompactSpace P] [T2Space P] [TotallyDisconnectedSpace P]
    {I : Type 1} [Finite I] {μ : I → P}
    (hμ : IsEpimorphicallyFreeProCGroupOnConvergingSet
      (C := FiniteGroupClass.pGroup p) I P μ) (i : I) :
    TopologicalAbelianization.mk P (μ i) ≠ 1 := by
  intro h
  have hc := actualFreeProPAbelianCoordinate_basis hμ i
  rw [h] at hc
  change actualFreeProPAbelianCoordinate hμ i 0 = 1 at hc
  rw [map_zero] at hc
  exact zero_ne_one hc

/-- The actual target curve supplies a primitive inertia generator, so a
nontrivial detected intersection identifies its whole primary abelian inertia image. -/
theorem primary_boundary_line_eq_of_nontrivial_intersection
    {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] [IsCurveOver K F] (M : CurveModel K F)
    {X : Scheme} [IsIntegral X] [IsNormalIntegral X] [IsLocallyNoetherian X] [CompactSpace X]
    (j : X ⟶ M.C) [IsOpenImmersion j] [QuasiCompact j] [QuasiSeparated j]
    (hj : DenseRange j) [Algebra F X.functionField]
    (hfield : algebraMap F X.functionField =
      (j.denseFieldMap hj).comp M.ffEquiv.toRingHom)
    {Ω : Type} [Field Ω] [Algebra X.functionField Ω] [Algebra F Ω]
    [IsScalarTower F X.functionField Ω]
    [IsSepClosed Ω] [IsSepClosure X.functionField Ω] [IsSepClosure F Ω]
    [Algebra K Ω]
    [∀ q : M.openBoundaryPlaces j, Algebra q.val.toValuationSubring Ω]
    [∀ q : M.openBoundaryPlaces j, IsScalarTower q.val.toValuationSubring F Ω]
    [∀ q : M.openBoundaryPlaces j, IsScalarTower K q.val.toValuationSubring Ω]
    (Qfamily : ∀ q : M.openBoundaryPlaces j,
      Ideal (normalizationCommAlgCat q.val.toValuationSubring Ω))
    [∀ q, (Qfamily q).IsMaximal] [Nontrivial (M.openBoundaryPlaces j)]
    (p : ℕ) [Fact p.Prime]
    {P Q : Type 1} [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
    [CompactSpace P] [T2Space P] [TotallyDisconnectedSpace P]
    [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
    [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q]
    {I : Type 1} [Finite I] {μ : I → P}
    (hμ : IsEpimorphicallyFreeProCGroupOnConvergingSet
      (C := FiniteGroupClass.pGroup p) I P μ) (i : I)
    (α : TopologicalAbelianization P ≃ₜ* TopologicalAbelianization Q)
    (π : Aut (fiber (X.genericExtensionMorphism Ω)) →ₜ* Q)
    (hπ : IsMaximalProCQuotient (FiniteGroupClass.pGroup p) π.toMonoidHom)
    (hinter : ∃ (q : M.openBoundaryPlaces j) (y : TopologicalAbelianization Q), y ≠ 1 ∧
      y ∈ (Subgroup.zpowers (α (TopologicalAbelianization.mk P (μ i)))).topologicalClosure ∧
      y ∈ (genericPlaceInertia X q.val (Qfamily q)).map
        ((TopologicalAbelianization.mkₜ Q).comp π).toMonoidHom) :
    ∃ q : M.openBoundaryPlaces j,
      (Subgroup.zpowers (α (TopologicalAbelianization.mk P (μ i)))).topologicalClosure =
        (genericPlaceInertia X q.val (Qfamily q)).map
          ((TopologicalAbelianization.mkₜ Q).comp π).toMonoidHom := by
  obtain ⟨q, y, hy, hyS, hyT⟩ := hinter
  obtain ⟨w, hw⟩ := exists_ne q
  obtain ⟨J, ν, hcard, hν, j₀, hgen⟩ :=
    exists_freeProPBasis_generating_boundaryInertia M j hj hfield q w (Ne.symm hw)
      (Qfamily q) p Q π hπ
  let : Finite J := Cardinal.mk_lt_aleph0_iff.mp (by
    rw [hcard]
    exact Cardinal.natCast_lt_aleph0)
  have hT : (genericPlaceInertia X q.val (Qfamily q)).map
      ((TopologicalAbelianization.mkₜ Q).comp π).toMonoidHom =
      (Subgroup.zpowers (TopologicalAbelianization.mk Q (ν j₀))).topologicalClosure := by
    have hmap := Subgroup.map_map (genericPlaceInertia X q.val (Qfamily q))
      (TopologicalAbelianization.mk Q) π.toMonoidHom
    have hgenAb := congrArg
      (fun T : Subgroup Q => T.map (TopologicalAbelianization.mk Q)) hgen.symm
    exact hmap.symm.trans (hgenAb.trans
      (ContinuousMonoidHom.map_closure_zpowers (TopologicalAbelianization.mkₜ Q) (ν j₀)))
  have hline := actualFreeProPAbelian_primitive_lines_eq_of_intersection
    hμ hν α i j₀ y hyS (hT ▸ hyT) hy
  exact ⟨q, hline.trans hT.symm⟩

end AnabelianGeometry.GeometricFundamentalGroup

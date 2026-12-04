module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AnabelianGeometry.WeightFiltration.SharedKummerArithmeticLabel
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.SplitSchemeIsoPrimaryRealization

/-! # Realization at the shared split generic ambient -/

public section

noncomputable section

open CategoryTheory CategoryTheory.PreGaloisCategory AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open AlgebraicGeometry.ProjSpace
open AlgebraicCurve SchemeTheory EtaleFundamentalGroups.Inertia
open ProCGroups ProCGroups.ProC
open AnabelianGeometry.ArithmeticIsomorphisms AnabelianGeometry.CuspidalInertia
open AnabelianGeometry.ProjectiveLine
open scoped RatFunc

namespace AnabelianGeometry.WeightFiltration

attribute [local instance] MvPolynomial.gradedAlgebra Polynomial.algebra
  rationalConfigurationGeometricFieldAlgebra rationalConfigurationGeometricConstantAlgebra
  rationalConfigurationGeometricField_scalarTower compactMarkedCuspKernel

/-- The common rational coordinate gives one literal coefficient point
for every geometric open of a split configuration. -/
theorem rationalConfigurationSharedAmbient_geometricCoefficient
    (k κ : Type) [Field k] [Field κ] [Algebra k κ]
    (s : Finset (Projectivization k (k × k)))
    (Ω : Type) [Field Ω] [Algebra (RatFunc κ) Ω] :
    let : Algebra (originalFieldGeometricScheme k κ s).functionField Ω :=
      rationalConfigurationSharedAmbientAlgebra k κ s Ω
    let : Algebra κ Ω := ((algebraMap (RatFunc κ) Ω).comp (algebraMap κ (RatFunc κ))).toAlgebra
    (originalFieldGeometricScheme k κ s).genericExtensionMorphism Ω ≫
        Limits.pullback.fst (Spec.algebraMap k κ) ((rationalConfigurationOpen s).ι ≫ π k 1) =
      ξ κ Ω := by
  intro ambient coeff
  let U := originalFieldGeometricScheme k κ s
  let M := projectiveLineRatFuncModel κ
  let j : U ⟶ M.C := rationalConfigurationBaseChangeChart k κ s
  let : IsOpenImmersion j := rationalConfigurationBaseChangeChart_isOpenImmersion k κ s
  let : IsScalarTower (RatFunc κ) U.functionField Ω :=
    IsScalarTower.of_algebraMap_eq' (rationalConfigurationSharedAmbient_map k κ s Ω).symm
  let : IsScalarTower κ (RatFunc κ) Ω := IsScalarTower.of_algebraMap_eq' rfl
  have hpoint : U.genericExtensionMorphism Ω =
      Spec.map (CommRingCat.ofHom (algebraMap (RatFunc κ) Ω)) ≫
        rationalConfigurationGeometricGenericPoint k κ s := by
    simpa only [Category.comp_id] using
      rationalConfigurationGenericPoint_hchartpoint_of_hfield k κ s
        (rationalConfigurationGeometricFunctionFieldEquiv_hfield k κ s)
  have hbase : j ≫ M.toBase =
      Limits.pullback.fst (Spec.algebraMap k κ) ((rationalConfigurationOpen s).ι ≫ π k 1) :=
    rationalConfigurationBaseChangeChart_comp_π k κ s
  exact ((congrArg (U.genericExtensionMorphism Ω ≫ ·) hbase).symm.trans
    ((congrArg (· ≫ j ≫ M.toBase) hpoint).trans
      (CurveModel.functionFieldChartPoint_open_ambient_comp_toBase M j)))

/-- At the shared geometric ambient, the recovered projective map realizes
the given split marked equivalence when its common cusp parameter is one. -/
theorem bare_rationalConfiguration_sharedAmbient_realization_of_unit_one
    (k κ : Type) [Field k] [CharZero k] [Field.FG k]
    [Field κ] [CharZero κ] [IsAlgClosed κ] [Algebra k κ] [IsAlgClosure k κ]
    (s t : Finset (Projectivization k (k × k))) (ht : 3 ≤ t.card)
    (Ω : Type) [Field Ω] [Algebra (RatFunc κ) Ω] [IsAlgClosure (RatFunc κ) Ω]
    (ell : ℕ) [Fact ell.Prime]
    (H : (k × k) ≃ₗ[k] (k × k)) (τ : s ≃ t)
    (hτ : ∀ c : s, projectiveLinearEquiv H c.val = (τ c).val)
    (I : (rationalConfigurationOpen s : Scheme) ≅ (rationalConfigurationOpen t : Scheme))
    (hI : I.hom ≫ ((rationalConfigurationOpen t).ι ≫ π k 1) =
      (rationalConfigurationOpen s).ι ≫ π k 1)
    (hChart : I.hom ≫ (rationalConfigurationOpen t).ι =
      (rationalConfigurationOpen s).ι ≫ (pairLinearCoordinateIso H).hom)
    (E : Multiplicative ℤ_[ell] ≃ₜ*
      ((primeToRootsSystem κ κ).inverseLimit ⧸
        proCResidualCore (FiniteGroupClass.pGroup ell) (primeToRootsSystem κ κ).inverseLimit))
    (u : ℤ_[ell]ˣ) (hu : u = 1) :
    let : Algebra (originalFieldGeometricScheme k κ s).functionField Ω :=
      rationalConfigurationSharedAmbientAlgebra k κ s Ω
    let : Algebra (originalFieldGeometricScheme k κ t).functionField Ω :=
      rationalConfigurationSharedAmbientAlgebra k κ t Ω
    let : IsAlgClosed Ω := IsAlgClosure.isAlgClosed (RatFunc κ)
    let : IsAlgClosure (originalFieldGeometricScheme k κ s).functionField Ω :=
      rationalConfigurationSharedAmbient_isAlgClosure k κ s Ω
    let : IsAlgClosure (originalFieldGeometricScheme k κ t).functionField Ω :=
      rationalConfigurationSharedAmbient_isAlgClosure k κ t Ω
    let x := rationalConfigurationArithmeticBasePoint k κ s Ω
    let y := rationalConfigurationArithmeticBasePoint k κ t Ω
    let q := rationalConfigurationArithmeticProjection k κ s Ω
    let r := rationalConfigurationArithmeticProjection k κ t Ω
    let Q := rationalConfigurationRetainedProjection k κ s Ω ell
    let R := rationalConfigurationRetainedProjection k κ t Ω ell
    let ε := rationalConfigurationBoundaryPlaceEquiv k κ s
    let δ := rationalConfigurationBoundaryPlaceEquiv k κ t
    ∀ Φ : OverQuotientEquiv Q.toMonoidHom R.toMonoidHom,
      let α := rationalConfigurationMarkedPrimaryEquiv k κ s t Ω Ω ell Φ.val Φ.property
      (∀ c (a : ℤ_[ell]),
        α (rationalConfigurationPrimaryBoundaryHom k κ s Ω ell (ε c)
          (E (Multiplicative.ofAdd a))) =
        rationalConfigurationPrimaryBoundaryHom k κ t Ω ell (δ (τ c))
          (E (Multiplicative.ofAdd ((u : ℤ_[ell]) * a)))) →
      ∃ e : OverQuotientEquiv q.toMonoidHom r.toMonoidHom,
        (∃ w : fiber (x ≫ I.hom) ≅ fiber y, ∀ z,
          e.val z = continuousConjAut w (fundamentalGroupHom I.hom x z)) ∧
        GeometricInnerRelated Φ (e.proPMetabelian ell q r) := by
  intro sharedS sharedT cloΩ cloS cloT x y q r Q R ε δ Φ α hΦ
  let f := (rationalConfigurationOpen s).ι ≫ π k 1
  let g := (rationalConfigurationOpen t).ι ≫ π k 1
  let A := Spec.algebraMap k κ
  let xg := (originalFieldGeometricScheme k κ s).genericExtensionMorphism Ω
  let yg := (originalFieldGeometricScheme k κ t).genericExtensionMorphism Ω
  let C := pairLinearCoordinateIso (linearEquivFieldMap (algebraMap k κ) H)
  have hC : C.hom ≫ (projectiveLineRatFuncModel κ).toBase =
      (projectiveLineRatFuncModel κ).toBase :=
    linearCoordinateIso_hom_comp_π (finCoordinateEquiv (linearEquivFieldMap (algebraMap k κ) H))
  have hChartκ := rationalConfiguration_modelIso_chart_square k κ s t H I hI hChart
  have hxg : xg ≫ Limits.pullback.fst A f = yg ≫ Limits.pullback.fst A g :=
    (rationalConfigurationSharedAmbient_geometricCoefficient k κ s Ω).trans
      (rationalConfigurationSharedAmbient_geometricCoefficient k κ t Ω).symm
  refine bare_rationalConfiguration_geometricInnerRelated_of_schemeIso_boundary_parameters
    k κ s t ht Ω Ω ell I hI C hC hChartκ ?_ Φ ?_
  · intro _a _hpt w
    exact exists_schemeIso_marked_geometric_comparison k κ f g I hI xg yg hxg w
  · intro v z
    obtain ⟨c, rfl⟩ := ε.surjective v
    obtain ⟨a, rfl⟩ := E.surjective z
    have hw := rationalConfiguration_modelIso_boundaryPlaceEquiv k κ s t H τ hτ I hI hChart c
    subst u
    have hRaw :
        α (rationalConfigurationPrimaryBoundaryHom k κ s Ω ell (ε c) (E a)) =
          rationalConfigurationPrimaryBoundaryHom k κ t Ω ell (δ (τ c)) (E a) := by
      simpa only [Units.val_one, one_mul, ofAdd_toAdd] using hΦ c (Multiplicative.toAdd a)
    exact hRaw.trans (congrArg
      (fun w => rationalConfigurationPrimaryBoundaryHom k κ t Ω ell w (E a)) hw.symm)

end AnabelianGeometry.WeightFiltration

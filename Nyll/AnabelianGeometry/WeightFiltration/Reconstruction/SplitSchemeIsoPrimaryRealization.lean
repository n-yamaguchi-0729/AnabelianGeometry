module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AnabelianGeometry.WeightFiltration.MarkedModels.AlignedModelIsoPrimaryParameter
public import Nyll.AnabelianGeometry.WeightFiltration.BoundaryInertia.ProjectiveSchemeIsoBoundaryChart
public import Nyll.AnabelianGeometry.WeightFiltration.BoundaryInertia.SplitMarkedPrimaryFromBoundary
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.SplitMarkedPrimaryFaithfulness

/-!
# Primary realization for the original split marked map

An arithmetic scheme comparison that preserves the coefficient embedding
induces the given marked map once the recovered cusp permutation is realized
and its common roots parameter is the identity.
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.PreGaloisCategory AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open AlgebraicGeometry.ProjSpace
open AlgebraicCurve SchemeTheory EtaleFundamentalGroups.Inertia
open ProCGroups ProCGroups.ProC ProCGroups.Abelian
open AnabelianGeometry.ArithmeticIsomorphisms AnabelianGeometry.CuspidalInertia
open AnabelianGeometry.GeometricFundamentalGroup AnabelianGeometry.ProjectiveLine

namespace AnabelianGeometry.WeightFiltration

attribute [local instance] MvPolynomial.gradedAlgebra
  rationalConfigurationGeometricFieldAlgebra rationalConfigurationGeometricConstantAlgebra
  rationalConfigurationGeometricField_scalarTower
  placeBaseAmbientAlgebra placeBaseAmbientTower placeConstantAmbientTower
  proCResidualCore_isClosed residualQuotient_totallyDisconnectedSpace compactMarkedCuspKernel

/-- A split scheme isomorphism realizes the given actual marked comparison
when its boundary bijection and the original boundary parameters agree. -/
theorem bare_rationalConfiguration_geometricInnerRelated_of_schemeIso_boundary_parameters
    (k κ : Type) [Field k] [CharZero k] [Field.FG k]
    [Field κ] [CharZero κ] [IsAlgClosed κ] [Algebra k κ] [IsAlgClosure k κ]
    (s t : Finset (Projectivization k (k × k))) (ht : 3 ≤ t.card)
    (Ω Λ : Type) [Field Ω] [Field Λ] [IsAlgClosed Ω] [IsAlgClosed Λ]
    [Algebra (originalFieldGeometricScheme k κ s).functionField Ω]
    [Algebra (originalFieldGeometricScheme k κ t).functionField Λ]
    [IsAlgClosure (originalFieldGeometricScheme k κ s).functionField Ω]
    [IsAlgClosure (originalFieldGeometricScheme k κ t).functionField Λ]
    (ell : ℕ) [Fact ell.Prime] :
    let X := (rationalConfigurationOpen s : Scheme)
    let Y := (rationalConfigurationOpen t : Scheme)
    let f := (rationalConfigurationOpen s).ι ≫ π k 1
    let g := (rationalConfigurationOpen t).ι ≫ π k 1
    let A := Spec.algebraMap k κ
    let U := originalFieldGeometricScheme k κ s
    let V := originalFieldGeometricScheme k κ t
    let x := U.genericExtensionMorphism Ω
    let y := V.genericExtensionMorphism Λ
    let xA := rationalConfigurationArithmeticBasePoint k κ s Ω
    let yA := rationalConfigurationArithmeticBasePoint k κ t Λ
    let q := rationalConfigurationArithmeticProjection k κ s Ω
    let r := rationalConfigurationArithmeticProjection k κ t Λ
    let Q := rationalConfigurationRetainedProjection k κ s Ω ell
    let R := rationalConfigurationRetainedProjection k κ t Λ ell
    let M := projectiveLineRatFuncModel κ
    let jU : U ⟶ M.C := rationalConfigurationBaseChangeChart k κ s
    let jV : V ⟶ M.C := rationalConfigurationBaseChangeChart k κ t
    let : IsOpenImmersion jU := rationalConfigurationBaseChangeChart_isOpenImmersion k κ s
    let : IsOpenImmersion jV := rationalConfigurationBaseChangeChart_isOpenImmersion k κ t
    let : Algebra κ Ω := rationalConfigurationConstantAmbientAlgebra k κ s Ω
    let : Algebra κ Λ := rationalConfigurationConstantAmbientAlgebra k κ t Λ
    ∀ (I : X ≅ Y) (hI : I.hom ≫ g = f)
      (C : M.C ≅ M.C) (_hC : C.hom ≫ M.toBase = M.toBase),
      let J := coefficientBaseChangeSchemeIso A f g I hI
      ∀ (hJ : J.hom ≫ jV = jU ≫ C.hom),
        let τ := boundaryPlaceEquivOfModelIso M M jU jV C J hJ
        (∀ (a : Λ ≃ₐ[κ] Ω)
          (hpt : Spec.map (CommRingCat.ofHom a.toRingEquiv.toRingHom) ≫ y = x ≫ J.hom),
          let P := eqToIso (congrArg fiber hpt.symm) ≪≫
            (fiberSourceIso y (Scheme.Spec.mapIso a.toRingEquiv.toCommRingCatIso.op)).symm
          ∃ e : OverQuotientEquiv q.toMonoidHom r.toMonoidHom,
            (∃ u : fiber (xA ≫ I.hom) ≅ fiber yA, ∀ z,
              e.val z = continuousConjAut u (fundamentalGroupHom I.hom xA z)) ∧
            ∀ z : Aut (fiber x),
              e.val (fundamentalGroupHom (Limits.pullback.snd A f) x z) =
                fundamentalGroupHom (Limits.pullback.snd A g) y
                  (continuousConjAut P (fundamentalGroupHom J.hom x z))) →
        ∀ Φ : OverQuotientEquiv Q.toMonoidHom R.toMonoidHom,
          (∀ v z, rationalConfigurationMarkedPrimaryEquiv k κ s t Ω Λ ell Φ.val Φ.property
              (rationalConfigurationPrimaryBoundaryHom k κ s Ω ell v z) =
            rationalConfigurationPrimaryBoundaryHom k κ t Λ ell (τ v) z) →
          ∃ e : OverQuotientEquiv q.toMonoidHom r.toMonoidHom,
            (∃ u : fiber (xA ≫ I.hom) ≅ fiber yA, ∀ z,
              e.val z = continuousConjAut u (fundamentalGroupHom I.hom xA z)) ∧
            GeometricInnerRelated Φ (e.proPMetabelian ell q r) := by
  intro X Y f g A U V x y xA yA q r Q R M jU jV ojU ojV aκΩ aκΛ
    I hI C hC J hJ τ hCompare Φ hΦ
  let : IsOpenImmersion jU := ojU
  let : IsOpenImmersion jV := ojV
  let : Algebra κ Ω := aκΩ
  let : Algebra κ Λ := aκΛ
  let : CharZero U.functionField := Algebra.charZero_of_charZero (R := κ) (A := U.functionField)
  let : CharZero V.functionField := Algebra.charZero_of_charZero (R := κ) (A := V.functionField)
  let : Algebra (RatFunc κ) Ω := rationalConfigurationGeometricAmbientAlgebra k κ s Ω
  let : Algebra (RatFunc κ) Λ := rationalConfigurationGeometricAmbientAlgebra k κ t Λ
  let : IsScalarTower (RatFunc κ) U.functionField Ω := IsScalarTower.of_algebraMap_eq' rfl
  let : IsScalarTower (RatFunc κ) V.functionField Λ := IsScalarTower.of_algebraMap_eq' rfl
  let : IsScalarTower κ (RatFunc κ) Ω := IsScalarTower.of_algebraMap_eq' rfl
  let : IsScalarTower κ (RatFunc κ) Λ := IsScalarTower.of_algebraMap_eq' rfl
  let : IsAlgClosure (RatFunc κ) Ω := rationalConfigurationAmbient_isAlgClosure_geometric k κ s Ω
  let : IsAlgClosure (RatFunc κ) Λ := rationalConfigurationAmbient_isAlgClosure_geometric k κ t Λ
  let : IsSepClosure (RatFunc κ) Ω := inferInstance
  let : IsSepClosure (RatFunc κ) Λ := inferInstance
  let : IsSepClosure U.functionField Ω := inferInstance
  let : IsSepClosure V.functionField Λ := inferInstance
  let : Module.IsTorsionFree U.functionField Ω := inferInstance
  let : Module.IsTorsionFree V.functionField Λ := inferInstance
  let Q₀ := M.boundaryNormalizationPrimes (Ω := Ω) jU
  let R₀ := M.boundaryNormalizationPrimes (Ω := Λ) jV
  let : ∀ v, (Q₀ v).IsMaximal := M.boundaryNormalizationPrimes_isMaximal (Ω := Ω) jU
  let : ∀ w, (R₀ w).IsMaximal := M.boundaryNormalizationPrimes_isMaximal (Ω := Λ) jV
  have hjU : DenseRange jU := rationalConfigurationBaseChangeChart_denseRange k κ s
  have hjV : DenseRange jV := rationalConfigurationBaseChangeChart_denseRange k κ t
  have hfU := rationalConfigurationGeometricFunctionFieldEquiv_hfield k κ s
  have hfV := rationalConfigurationGeometricFunctionFieldEquiv_hfield k κ t
  obtain ⟨e, he, hp⟩ :=
    exists_aligned_modelIso_markedPrimary_boundary_parameter f g I hI M M jU jV hjU hjV
      hfU hfV Q₀ R₀ C hC hJ ell hCompare
  let Ψ := e.proPMetabelian ell q r
  refine ⟨e, he, bare_rationalConfiguration_geometricInnerRelated_of_equal_primary
    k κ s t ht Ω Λ ell Φ Ψ ?_⟩
  apply bare_rationalConfiguration_markedPrimary_eq_of_boundary_parameters k κ s t Ω Λ ell Φ Ψ
  intro v b
  obtain ⟨z, rfl⟩ := QuotientGroup.mk'_surjective _ b
  let β := rationalConfigurationMarkedPrimaryEquiv k κ s t Ω Λ ell Ψ.val Ψ.property
  have hs := rationalConfigurationPrimaryBoundaryHom_apply_mk k κ s Ω ell v z
  have ht := rationalConfigurationPrimaryBoundaryHom_apply_mk k κ t Λ ell (τ v) z
  exact (hΦ v _).trans (ht.trans ((hp v z).symm.trans (congrArg β hs.symm)))

/-- The recovered parameter with common unit one agrees with the actual
boundary comparison of the recovered projective isomorphism. -/
theorem rationalConfiguration_projective_boundary_parameters_of_unit_one
    (k κ : Type) [Field k] [CharZero k] [Field.FG k]
    [Field κ] [CharZero κ] [IsAlgClosed κ] [Algebra k κ] [IsAlgClosure k κ]
    (s t : Finset (Projectivization k (k × k)))
    (Ω Λ : Type) [Field Ω] [Field Λ] [IsAlgClosed Ω] [IsAlgClosed Λ]
    [Algebra (originalFieldGeometricScheme k κ s).functionField Ω]
    [Algebra (originalFieldGeometricScheme k κ t).functionField Λ]
    [IsAlgClosure (originalFieldGeometricScheme k κ s).functionField Ω]
    [IsAlgClosure (originalFieldGeometricScheme k κ t).functionField Λ]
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
    let Q := rationalConfigurationRetainedProjection k κ s Ω ell
    let R := rationalConfigurationRetainedProjection k κ t Λ ell
    let ε := rationalConfigurationBoundaryPlaceEquiv k κ s
    let δ := rationalConfigurationBoundaryPlaceEquiv k κ t
    let f := (rationalConfigurationOpen s).ι ≫ π k 1
    let g := (rationalConfigurationOpen t).ι ≫ π k 1
    let J := coefficientBaseChangeSchemeIso (Spec.algebraMap k κ) f g I hI
    let C := pairLinearCoordinateIso (linearEquivFieldMap (algebraMap k κ) H)
    let hJ := rationalConfiguration_modelIso_chart_square k κ s t H I hI hChart
    let M := projectiveLineRatFuncModel κ
    let jU := rationalConfigurationBaseChangeChart k κ s
    let jV := rationalConfigurationBaseChangeChart k κ t
    let w := boundaryPlaceEquivOfModelIso M M jU jV C J hJ
    ∀ Φ : OverQuotientEquiv Q.toMonoidHom R.toMonoidHom,
      let α := rationalConfigurationMarkedPrimaryEquiv k κ s t Ω Λ ell Φ.val Φ.property
      (∀ c (a : ℤ_[ell]),
        α (rationalConfigurationPrimaryBoundaryHom k κ s Ω ell (ε c)
          (E (Multiplicative.ofAdd a))) =
        rationalConfigurationPrimaryBoundaryHom k κ t Λ ell (δ (τ c))
          (E (Multiplicative.ofAdd ((u : ℤ_[ell]) * a)))) →
      ∀ v z, α (rationalConfigurationPrimaryBoundaryHom k κ s Ω ell v z) =
        rationalConfigurationPrimaryBoundaryHom k κ t Λ ell (w v) z := by
  intro Q R ε δ f g J C hJ M jU jV w Φ α HΦ v z
  obtain ⟨c, rfl⟩ := ε.surjective v
  obtain ⟨a, rfl⟩ := E.surjective z
  have hw : w (ε c) = δ (τ c) :=
    rationalConfiguration_modelIso_boundaryPlaceEquiv k κ s t H τ hτ I hI hChart c
  subst u
  simpa only [hw, Units.val_one, one_mul, ofAdd_toAdd] using
    HΦ c (Multiplicative.toAdd a)

end AnabelianGeometry.WeightFiltration

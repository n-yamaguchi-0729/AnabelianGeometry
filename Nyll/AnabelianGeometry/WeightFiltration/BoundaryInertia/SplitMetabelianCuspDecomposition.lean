module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AnabelianGeometry.WeightFiltration.RationalConfigurations.BareRationalCuspDecompositionProjection
public import Nyll.ProCGroups.ProC.MaximalQuotients.ResidualUniversalProperty
public import Nyll.AnabelianGeometry.CuspidalInertia.ArithmeticMetabelianCuspAction
public import Nyll.AnabelianGeometry.GeometricFundamentalGroup.OpenCurves.CurveInertiaMetabelianNormalizer
public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.MetabelianQuotients.CurveArithmeticMetabelianKernel
public import Nyll.AnabelianGeometry.GeometricFundamentalGroup.CurveMetabelianConjugation

/-!
# Actual decomposition groups of split cusps in the metabelian quotient

The original decomposition image uses the chosen normalization prime.
It still surjects onto the constant Galois group after pro-p metabelian
reduction. Geometric self-normalization identifies this image with the
normalizer of the corresponding metabelian inertia subgroup.
-/

public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicCurve AlgebraicGeometry.FiniteEtale
open AlgebraicGeometry.ProjSpace SchemeTheory EtaleFundamentalGroups.Inertia
open ProCGroups ProCGroups.ProC ProCGroups.FiniteStepSolvableQuotients
open AnabelianGeometry.GeometricFundamentalGroup
open scoped RatFunc

namespace AnabelianGeometry.WeightFiltration

attribute [local instance] MvPolynomial.gradedAlgebra Polynomial.algebra
  rationalConfigurationGeometricFieldAlgebra rationalConfigurationGeometricConstantAlgebra
  rationalConfigurationGeometricField_scalarTower RatFunc.algebraSMul
  placeBaseAmbientAlgebra placeBaseAmbientTower placeConstantAmbientTower
  proCResidualCore_isClosed residualQuotient_totallyDisconnectedSpace compactArithmeticCurveKernel

variable
    (k κ : Type) [Field k] [CharZero k]
    [Field κ] [CharZero κ] [IsAlgClosed κ] [Algebra k κ]
    (s : Finset (Projectivization k (k × k)))
    (Ω : Type) [Field Ω] [IsAlgClosed Ω]
    [Algebra (originalFieldGeometricScheme k κ s).functionField Ω]
    [IsAlgClosure (originalFieldGeometricScheme k κ s).functionField Ω]
    (ell : ℕ) [Fact ell.Prime]

local notation "Δ" => rationalConfigurationGeometricGroup k κ s Ω
local notation "B" => CurveModel.openBoundaryPlaces (projectiveLineRatFuncModel κ)
  (rationalConfigurationBaseChangeChart k κ s)
local notation "I" => rationalConfigurationChosenInertia k κ s Ω

/-- A split cusp in the original curve has self-normalizing geometric
inertia in the pro-p metabelian quotient. -/
theorem rationalConfigurationMetabelianInertia_self_normalizing
    (v : B) (hs : 3 ≤ s.card) :
    let J := (I v).map (proPMetabelianMk ell Δ).toMonoidHom
    Subgroup.normalizer J.carrier = J := by
  intro J
  let U := originalFieldGeometricScheme k κ s
  let M := projectiveLineRatFuncModel κ
  let j : U ⟶ M.C := rationalConfigurationBaseChangeChart k κ s
  let : IsOpenImmersion j := inferInstanceAs
    (IsOpenImmersion (rationalConfigurationBaseChangeChart k κ s))
  let : QuasiCompact j := inferInstanceAs
    (QuasiCompact (rationalConfigurationBaseChangeChart k κ s))
  let : QuasiSeparated j := inferInstanceAs
    (QuasiSeparated (rationalConfigurationBaseChangeChart k κ s))
  let : CharZero U.functionField := Algebra.charZero_of_charZero (R := κ) (A := U.functionField)
  let : IsSepClosure U.functionField Ω := inferInstance
  let : Algebra (RatFunc κ) Ω := rationalConfigurationGeometricAmbientAlgebra k κ s Ω
  let : Algebra κ Ω := rationalConfigurationConstantAmbientAlgebra k κ s Ω
  let : IsScalarTower (RatFunc κ) U.functionField Ω := IsScalarTower.of_algebraMap_eq' rfl
  let : IsScalarTower κ (RatFunc κ) Ω := IsScalarTower.of_algebraMap_eq' rfl
  let : IsAlgClosure (RatFunc κ) Ω :=
    rationalConfigurationAmbient_isAlgClosure_geometric k κ s Ω
  let : IsSepClosure (RatFunc κ) Ω := inferInstance
  let : IsCurveOver κ (RatFunc κ) := AlgebraicCurve.instIsCurveOverRatFunc κ
  let : Nontrivial B := rationalConfigurationBoundaryPlaces_nontrivial k κ s hs
  let Q := M.boundaryNormalizationPrimes (Ω := Ω) j v
  have hj : DenseRange j := rationalConfigurationBaseChangeChart_denseRange k κ s
  have hfield : algebraMap (RatFunc κ) U.functionField =
      (j.denseFieldMap hj).comp M.ffEquiv.toRingHom :=
    rationalConfigurationGeometricFunctionFieldEquiv_hfield k κ s
  let P := Δ ⧸ proCResidualCore (FiniteGroupClass.pGroup ell) Δ
  let π₀ : Δ →ₜ* P := ContinuousMonoidHom.quotientMk
    (proCResidualCore (FiniteGroupClass.pGroup ell) Δ)
  have hπ₀ : IsMaximalProCQuotient (FiniteGroupClass.pGroup ell) π₀.toMonoidHom :=
    isMaximalProCQuotient_residualCore (FiniteGroupClass.pGroup_formation ell)
      (FiniteGroupClass.pGroup_hereditary ell)
  obtain ⟨w, hw⟩ := exists_ne v
  have h := curve_metabelian_boundaryInertia_self_normalizing
    M j hj hfield v w hw.symm Q ell P π₀ hπ₀
  have hJ : (I v).map (proPMetabelianMk ell Δ).toMonoidHom =
      ((genericPlaceInertia U v.val Q).map π₀.toMonoidHom).map (toMaxSolvQuot P 2) := by
    exact (Subgroup.map_map (genericPlaceInertia U v.val Q)
      (toMaxSolvQuot P 2) π₀.toMonoidHom).symm
  change Subgroup.normalizer ((I v).map (proPMetabelianMk ell Δ).toMonoidHom).carrier =
    (I v).map (proPMetabelianMk ell Δ).toMonoidHom
  rw [hJ]
  exact h

variable [Field.FG k] [IsAlgClosure k κ]

/-- The arithmetic image of the chosen split-cusp decomposition subgroup is
the full normalizer of the actual metabelian inertia image. -/
theorem rationalConfigurationMetabelianDecomposition_eq_normalizer
    (v : B) (hs : 3 ≤ s.card) :
    let q := arithmeticFundamentalGroupHom k κ ((rationalConfigurationOpen s).ι ≫ π k 1)
      (rationalConfigurationArithmeticBasePoint k κ s Ω)
    let qout := arithmeticProPMetabelianMk ell q
    let Iarith := (((I v).map (rationalConfigurationGeometricInclusion k κ s Ω).toMonoidHom).map
      qout.toMonoidHom)
    (rationalConfigurationChosenDecomposition k κ s Ω v).map qout.toMonoidHom =
      Subgroup.normalizer Iarith.carrier := by
  intro q qout Iarith
  let E := geometricProPMetabelianKernelEquiv k κ (rationalConfigurationOpen s : Scheme)
    ((rationalConfigurationOpen s).ι ≫ π k 1)
    ((originalFieldGeometricScheme k κ s).genericExtensionMorphism Ω) ell
  let ι := (ContinuousMonoidHom.subtype
    (arithmeticProPMetabelianProjection ell q).toMonoidHom.ker).comp
      (ContinuousMonoidHom.ofClass E)
  let J := (I v).map (proPMetabelianMk ell Δ).toMonoidHom
  have hι : Function.Injective ι := fun _ _ h => E.injective (Subtype.ext h)
  have hker : ι.toMonoidHom.range =
      (arithmeticProPMetabelianProjection ell q).toMonoidHom.ker := by
    ext z
    constructor
    · rintro ⟨a, rfl⟩
      exact (E a).property
    · intro hz
      obtain ⟨a, ha⟩ := E.surjective ⟨z, hz⟩
      exact ⟨a, congrArg Subtype.val ha⟩
  have hdiagram (g : Δ) : ι (proPMetabelianMk ell Δ g) =
      qout (rationalConfigurationGeometricInclusion k κ s Ω g) :=
    geometricProPMetabelianKernelEquiv_apply_mk k κ (rationalConfigurationOpen s : Scheme)
      ((rationalConfigurationOpen s).ι ≫ π k 1)
      ((originalFieldGeometricScheme k κ s).genericExtensionMorphism Ω) ell g
  have hI : J.map ι.toMonoidHom = Iarith := by
    change ((I v).map (proPMetabelianMk ell Δ).toMonoidHom).map ι.toMonoidHom =
      ((I v).map (rationalConfigurationGeometricInclusion k κ s Ω).toMonoidHom).map
        qout.toMonoidHom
    rw [Subgroup.map_map, Subgroup.map_map]
    apply congrArg (fun f => (I v).map f)
    apply MonoidHom.ext
    exact hdiagram
  have hD : rationalConfigurationChosenDecomposition k κ s Ω v = Subgroup.normalizer
      ((I v).map (rationalConfigurationGeometricInclusion k κ s Ω).toMonoidHom).carrier :=
    rationalConfigurationChosenDecomposition_eq_normalizer k κ s Ω v hs
  rw [← hI]
  apply arithmeticImage_normalizer_eq_of_full_image ι.toMonoidHom
    (arithmeticProPMetabelianProjection ell q).toMonoidHom hι hker J
    (rationalConfigurationMetabelianInertia_self_normalizing k κ s Ω ell v hs)
  · rw [hI]
    apply Subgroup.map_mono
    rw [hD]
    exact ((I v).map (rationalConfigurationGeometricInclusion k κ s Ω).toMonoidHom).le_normalizer
  · rw [hI, hD]
    exact Subgroup.le_normalizer_map _
  · intro σ
    obtain ⟨d, hd⟩ :=
      rationalConfigurationChosenDecomposition_arithmetic_surjective k κ s Ω v σ
    exact ⟨qout d.val, ⟨d.val, d.property, rfl⟩,
      (arithmeticProPMetabelianProjection_mk ell q d.val).trans hd⟩

end AnabelianGeometry.WeightFiltration

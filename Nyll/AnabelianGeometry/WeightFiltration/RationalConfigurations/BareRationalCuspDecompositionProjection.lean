/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/
module

public import Nyll.SchemeTheory.FunctionFields.RatFuncScalarAction
public import Nyll.AnabelianGeometry.WeightFiltration.RationalConfigurations.BareRationalCuspDecomposition

/-! # Raw membership in the chosen decomposition image -/

@[expose] public section

noncomputable section
open CategoryTheory CategoryTheory.PreGaloisCategory AlgebraicGeometry AlgebraicCurve
open AlgebraicGeometry.FiniteEtale
open AlgebraicGeometry.ProjSpace SchemeTheory EtaleFundamentalGroups.Inertia
open AnabelianGeometry.KummerTheory
open scoped RatFunc

namespace AnabelianGeometry.WeightFiltration

attribute [local instance] MvPolynomial.gradedAlgebra Polynomial.algebra
  rationalConfigurationGeometricFieldAlgebra rationalConfigurationGeometricConstantAlgebra
  rationalConfigurationGeometricField_scalarTower
  placeBaseAmbientAlgebra placeBaseAmbientTower placeConstantAmbientTower
  normalizationCommAlgGaloisAction

attribute [local instance 2000] RatFunc.algebraSMul

private theorem decompositionSubgroupAtEqualPoint_mem_range
    {G : Type*} [Group G] {X : Scheme} {Ω : Type} [Field Ω]
    {x y : Spec (.of Ω) ⟶ X} (h : x = y)
    (d : G →* Aut (fiber x)) (γ : Aut (fiber y)) :
    γ ∈ decompositionSubgroupAtEqualPoint h d.range ↔
      ∃ δ : G, Eq.ndrec (motive := fun z : Spec (.of Ω) ⟶ X => Aut (fiber z))
        (d δ) h = γ := by
  subst y
  rfl

private theorem projectionAutAtEqualPoint_eq_continuousConjAut
    {X : Scheme} {Ω : Type} [Field Ω]
    {x y : Spec (.of Ω) ⟶ X} (h : x = y) (γ : Aut (fiber x)) :
    Eq.ndrec (motive := fun z : Spec (.of Ω) ⟶ X => Aut (fiber z)) γ h =
      continuousConjAut (eqToIso (congrArg fiber h)) γ := by
  subst y
  apply Aut.ext
  ext Z z
  rfl

private theorem decompositionSubgroupAtEqualPoint_mem_range_conj
    {G : Type*} [Group G] {X : Scheme} {Ω : Type} [Field Ω]
    {x y : Spec (.of Ω) ⟶ X} (h : x = y)
    (d : G →* Aut (fiber x)) (γ : Aut (fiber y)) :
    γ ∈ decompositionSubgroupAtEqualPoint h d.range ↔
      ∃ δ : G, continuousConjAut (eqToIso (congrArg fiber h)) (d δ) = γ := by
  rw [decompositionSubgroupAtEqualPoint_mem_range]
  simp only [projectionAutAtEqualPoint_eq_continuousConjAut]

/-- Membership in the actual chosen decomposition image is equivalent to a
lift in the SAME raw normalization-prime decomposition group. The original
field-source point equality is constructed internally, and its equality-induced
fiber conjugation is retained explicitly. -/
theorem rationalConfigurationChosenDecomposition_mem_iff_exists_raw
    (k κ : Type) [Field k] [CharZero k] [Field.FG k]
    [Field κ] [CharZero κ] [IsAlgClosed κ] [Algebra k κ] [IsAlgClosure k κ]
    (s : Finset (Projectivization k (k × k)))
    (Ω : Type) [Field Ω] [IsAlgClosed Ω]
    [Algebra (originalFieldGeometricScheme k κ s).functionField Ω]
    [IsAlgClosure (originalFieldGeometricScheme k κ s).functionField Ω]
    (p : (projectiveLineRatFuncModel κ).openBoundaryPlaces
      (rationalConfigurationBaseChangeChart k κ s)) :
    let U := originalFieldGeometricScheme k κ s
    let M := projectiveLineRatFuncModel κ
    let j : U ⟶ M.C := rationalConfigurationBaseChangeChart k κ s
    let : Algebra (RatFunc κ) Ω := rationalConfigurationGeometricAmbientAlgebra k κ s Ω
    let : Algebra κ Ω := rationalConfigurationConstantAmbientAlgebra k κ s Ω
    let : Algebra (RatFunc k) Ω := rationalConfigurationArithmeticAmbientAlgebra k κ s Ω
    let : Algebra k Ω := rationalConfigurationBaseAmbientAlgebra k κ s Ω
    let ambient := rationalConfigurationAmbient_scalarTowers k κ s Ω
    let : IsScalarTower (RatFunc κ) U.functionField Ω := ambient.1
    let : IsScalarTower κ (RatFunc κ) Ω := ambient.2.1
    let : IsScalarTower κ U.functionField Ω := ambient.2.2.1
    let : IsScalarTower (RatFunc k) (RatFunc κ) Ω := ambient.2.2.2.1
    let : IsScalarTower k κ Ω := ambient.2.2.2.2.1
    let : IsScalarTower k (RatFunc k) Ω := ambient.2.2.2.2.2
    let : IsAlgClosure (RatFunc k) Ω :=
      rationalConfigurationAmbient_isAlgClosure_arithmetic k κ s Ω
    let : IsSepClosure (RatFunc k) Ω := inferInstance
    let : IsGalois (RatFunc k) Ω := inferInstance
    let V := (rationalConfiguration_every_boundaryPlace_exists_rationalPlace k κ s p).choose
    let hV : V.IsRational :=
      (rationalConfiguration_every_boundaryPlace_exists_rationalPlace k κ s p).choose_spec.1
    let hord : ∀ x : RatFunc k,
        p.val.ord (algebraMap (RatFunc k) (RatFunc κ) x) = V.ord x :=
      (rationalConfiguration_every_boundaryPlace_exists_rationalPlace k κ s p).choose_spec.2
    let Q := M.boundaryNormalizationPrimes (Ω := Ω) j
    let e := ratFuncRationalPlaceNormalizationEquiv V hV p.val hord (Ω := Ω)
    let Qa : Ideal (normalizationCommAlgCat V.toValuationSubring Ω) :=
      (Q p).comap e.symm.toRingHom
    let jarith := rationalConfigurationArithmeticGenericPoint k s
    let z := Spec.map (CommRingCat.ofHom (algebraMap (RatFunc k) Ω)) ≫ jarith
    ∃ hpoint : rationalConfigurationArithmeticBasePoint k κ s Ω = z,
      ∀ γ : rationalConfigurationArithmeticGroup k κ s Ω,
        γ ∈ rationalConfigurationChosenDecomposition k κ s Ω p ↔
          ∃ δ : normalizationDecompositionGroup V.toValuationSubring (RatFunc k) Ω Qa,
            continuousConjAut (eqToIso (congrArg fiber hpoint.symm))
              (fieldSourceAbsoluteGaloisHom (RatFunc k) Ω jarith δ.val) = γ := by
  intro U M j geometricAlgebra constantAlgebra arithmeticAlgebra baseAlgebra ambient
    geometricTower constantGeometricTower constantOriginalTower arithmeticGeometricTower
    baseConstantTower baseArithmeticTower arithmeticAlgClosure arithmeticSepClosure
    arithmeticGalois V hV hord Q e Qa jarith z
  let u : U ⟶ (rationalConfigurationOpen s : Scheme) :=
    Limits.pullback.snd (Spec.map (CommRingCat.ofHom (algebraMap k κ)))
      ((rationalConfigurationOpen s).ι ≫ π k 1)
  let jgeom := rationalConfigurationGeometricGenericPoint k κ s
  have hj : DenseRange j := rationalConfigurationBaseChangeChart_denseRange k κ s
  have hfield : algebraMap (RatFunc κ) U.functionField =
      (j.denseFieldMap hj).comp M.ffEquiv.toRingHom :=
    rationalConfigurationGeometricFunctionFieldEquiv_hfield k κ s
  have hchartpoint : U.genericExtensionMorphism Ω ≫ 𝟙 U =
      Spec.map (CommRingCat.ofHom (algebraMap (RatFunc κ) Ω)) ≫ jgeom :=
    rationalConfigurationGenericPoint_hchartpoint_of_hfield k κ s (Ω := Ω) hfield
  have hpoint :
      (Spec.map (CommRingCat.ofHom (algebraMap (RatFunc κ) Ω)) ≫ jgeom) ≫ u = z :=
    rationalConfigurationGenericPoint_hpoint k κ s (Ω := Ω)
  have hgeneric : U.genericExtensionMorphism Ω ≫ u = z := by
    rw [← hpoint, ← hchartpoint, Category.comp_id]
  let d := (fieldSourceAbsoluteGaloisHom (RatFunc k) Ω jarith).toMonoidHom.comp
    (normalizationDecompositionInclusion V.toValuationSubring (RatFunc k) Ω Qa)
  refine ⟨hgeneric, ?_⟩
  intro γ
  change γ ∈ decompositionSubgroupAtEqualPoint hgeneric.symm d.range ↔ _
  exact decompositionSubgroupAtEqualPoint_mem_range_conj hgeneric.symm d γ

end AnabelianGeometry.WeightFiltration

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.RationalConfigurations.BareRationalThirdCuspFiberCoordinates

/-!
# Fixed arithmetic labels for all finite cusp Kummer coordinates

Choose the label correction of the original arithmetic projection before
specifying the Kummer function, the exponent, or a cusp. Apply the same
third-cusp specialization to every cover with this fixed label.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.PreGaloisCategory AlgebraicGeometry AlgebraicCurve
open AlgebraicGeometry.FiniteEtale AlgebraicGeometry.ProjSpace SchemeTheory
open EtaleFundamentalGroups.Inertia AnabelianGeometry.KummerTheory
open scoped RatFunc FintypeCatDiscrete

namespace AnabelianGeometry.WeightFiltration

attribute [local instance] Classical.propDecidable
  MvPolynomial.gradedAlgebra Polynomial.algebra
  rationalConfigurationGeometricFieldAlgebra rationalConfigurationGeometricConstantAlgebra
  rationalConfigurationGeometricField_scalarTower
  rationalConfigurationOriginalFieldAlgebra rationalConfigurationOriginalConstantAlgebra
  placeBaseAmbientAlgebra placeBaseAmbientTower placeConstantAmbientTower
  normalizationCommAlgGaloisAction

attribute [local instance 2000] RatFunc.algebraSMul

/-- The correction of the literal root-field embedding in the original
arithmetic projection at this fixed base point. -/
def RationalConfigurationKummerLabel
    (k κ : Type) [Field k] [CharZero k] [Field κ] [Algebra k κ]
    [IsAlgClosed κ] [IsAlgClosure k κ]
    (s : Finset (Projectivization k (k × k)))
    (Ω : Type) [Field Ω] [IsAlgClosed Ω]
    [Algebra (originalFieldGeometricScheme k κ s).functionField Ω]
    (α : Gal(κ/k)) : Prop :=
  let x := rationalConfigurationArithmeticBasePoint k κ s Ω
  let : Algebra κ Ω := rationalConfigurationConstantAmbientAlgebra k κ s Ω
  ∀ (e : Spec (.of Ω) ≅ Spec (.of Ω)) (ρ : Ω →+* Ω)
    (_he : e.hom = Spec.map (CommRingCat.ofHom ρ)) (σ : Gal(κ/k))
    (_hρ : ρ.comp (algebraMap κ Ω) = (algebraMap κ Ω).comp σ.toRingHom)
    (hsource : e.hom ≫ x = x),
    arithmeticFundamentalGroupHom k κ ((rationalConfigurationOpen s).ι ≫ π k 1) x
        (Aut.of (fiberSourceIso x e ≪≫ eqToIso (congrArg fiber hsource))) = α * σ * α⁻¹

/-- The actual arithmetic projection supplies its correction before any
Kummer cover, exponent, or cusp is specified. -/
theorem exists_rationalConfigurationKummerLabel
    (k κ : Type) [Field k] [CharZero k] [Field κ] [Algebra k κ]
    [IsAlgClosed κ] [IsAlgClosure k κ]
    (s : Finset (Projectivization k (k × k)))
    (Ω : Type) [Field Ω] [IsAlgClosed Ω]
    [Algebra (originalFieldGeometricScheme k κ s).functionField Ω]
    [IsAlgClosure (originalFieldGeometricScheme k κ s).functionField Ω] :
    ∃ α : Gal(κ/k), RationalConfigurationKummerLabel k κ s Ω α := by
  let X := (rationalConfigurationOpen s : Scheme)
  let : Algebra X.functionField Ω := rationalConfigurationOriginalAmbientAlgebra k κ s Ω
  let : Algebra κ Ω := rationalConfigurationConstantAmbientAlgebra k κ s Ω
  let : Algebra k Ω := rationalConfigurationBaseAmbientAlgebra k κ s Ω
  let : IsScalarTower k κ Ω :=
    (rationalConfigurationAmbient_scalarTowers k κ s Ω).2.2.2.2.1
  let xi := rationalConfigurationArithmeticBasePoint k κ s Ω
  let f := (rationalConfigurationOpen s).ι ≫ π k 1
  have hsup := rationalConfigurationOriginalField_suppliers k κ s Ω
  have hpoint : xi = X.genericExtensionMorphism Ω := hsup.2.2.2.2.2.1
  have hbase : xi ≫ f = Spec.map (CommRingCat.ofHom (algebraMap k Ω)) :=
    (congrArg (fun y : Spec (.of Ω) ⟶ X => y ≫ f) hpoint).trans hsup.2.2.2.2.2.2.1
  exact arithmeticFundamentalGroupHom_sourceAction k κ Ω f xi hbase

private theorem fixed_root_source_data_of_label
    (k F κ Ω : Type) [Field k] [Field F] [Field κ] [Field Ω]
    [Algebra k κ] [Algebra F Ω] [Algebra κ Ω]
    [IsSepClosure k κ] [IsSepClosure F Ω] [IsSepClosed Ω]
    (X : Scheme) [IsIntegral X] [Algebra F X.functionField]
    [Algebra X.functionField Ω] [IsScalarTower F X.functionField Ω]
    [IsSepClosure X.functionField Ω]
    (E : F ≃+* X.functionField) (hfield : algebraMap F X.functionField = E.toRingHom)
    (f : X ⟶ Spec (.of k)) (x : Spec (.of Ω) ⟶ X)
    (n : ℕ) (W : FiniteEtale X) (b : Ω)
    (ts : Torsor (rootsOfUnity n κ) ((fiber x).obj W))
    (α : Gal(κ/k))
    (hα : ∀ (e : Spec (.of Ω) ≅ Spec (.of Ω)) (ρ : Ω →+* Ω)
      (_he : e.hom = Spec.map (CommRingCat.ofHom ρ)) (σ : Gal(κ/k))
      (_hρ : ρ.comp (algebraMap κ Ω) = (algebraMap κ Ω).comp σ.toRingHom)
      (hsource : e.hom ≫ x = x),
      arithmeticFundamentalGroupHom k κ f x
          (Aut.of (fiberSourceIso x e ≪≫ eqToIso (congrArg fiber hsource))) = α * σ * α⁻¹)
    (H : ArithmeticFiberRootCoordinate κ X Ω n W x b (algebraMap κ Ω) ts) :
    ∃ eBare : (fiber x).obj W ≃ {z : Ω // z ^ n = b},
      FixedRootSourceData k F κ Ω X f x (X.functionFieldChartPoint E) n W b ts α eBare := by
  obtain ⟨hp, eCan, hCan, eBare, hscale, hBare⟩ := H
  obtain ⟨hchart, haction⟩ := fieldChart_arithmeticRootCoordinate_fieldSource_eval
    F Ω X E hfield n W b x hp eCan hCan eBare hBare
  exact ⟨eBare, ⟨hscale, hchart, haction, hα⟩⟩

private theorem bare_fixed_root_source_data_of_label
    (k κ : Type) [Field k] [CharZero k] [Field κ] [IsAlgClosed κ]
    [Algebra k κ] [IsAlgClosure k κ]
    (s : Finset (Projectivization k (k × k)))
    (Ω : Type) [Field Ω] [IsAlgClosed Ω]
    [Algebra (originalFieldGeometricScheme k κ s).functionField Ω]
    [IsAlgClosure (originalFieldGeometricScheme k κ s).functionField Ω]
    (n : ℕ) (b : Ω) (W : FiniteEtale (rationalConfigurationOpen s : Scheme))
    (ts : Torsor (rootsOfUnity n κ)
      ((fiber (rationalConfigurationArithmeticBasePoint k κ s Ω)).obj W))
    (α : Gal(κ/k)) (hα : RationalConfigurationKummerLabel k κ s Ω α) :
    let X : Scheme := (rationalConfigurationOpen s : Scheme)
    let : Algebra X.functionField Ω := rationalConfigurationOriginalAmbientAlgebra k κ s Ω
    let : Algebra (RatFunc k) Ω := rationalConfigurationArithmeticAmbientAlgebra k κ s Ω
    let : Algebra κ Ω := rationalConfigurationConstantAmbientAlgebra k κ s Ω
    let : IsSepClosure X.functionField Ω :=
      (rationalConfigurationOriginalField_suppliers k κ s Ω).2.2.2.2.1
    let : IsAlgClosure (RatFunc k) Ω :=
      rationalConfigurationAmbient_isAlgClosure_arithmetic k κ s Ω
    let : IsSepClosure (RatFunc k) Ω := inferInstance
    let x := rationalConfigurationArithmeticBasePoint k κ s Ω
    ArithmeticFiberRootCoordinate κ X Ω n W x b (algebraMap κ Ω) ts →
    ∃ eBare : (fiber x).obj W ≃ {z : Ω // z ^ n = b},
      FixedRootSourceData k (RatFunc k) κ Ω X
        ((rationalConfigurationOpen s).ι ≫ π k 1) x
        (rationalConfigurationArithmeticGenericPoint k s) n W b ts α eBare := by
  intro X originalAlgebra arithmeticAlgebra constantAlgebra originalSepClosure
    arithmeticAlgClosure arithmeticSepClosure x H
  let : IsScalarTower (RatFunc k) X.functionField Ω :=
    (rationalConfigurationOriginalField_suppliers k κ s Ω).1
  exact fixed_root_source_data_of_label k (RatFunc k) κ Ω X
    (rationalConfigurationArithmeticFunctionFieldEquiv k s) rfl
    ((rationalConfigurationOpen s).ι ≫ π k 1) x n W b ts α hα H

/-- Specialize the same named Kummer fiber at any third cusp, retaining the
already chosen original arithmetic label at every exponent. -/
theorem rationalConfiguration_pair_thirdCusp_fiberCoordinates_fixed_label
    (k κ : Type) [Field k] [CharZero k] [Field.FG k]
    [Field κ] [CharZero κ] [IsAlgClosed κ] [Algebra k κ] [IsAlgClosure k κ]
    (s : Finset (Projectivization k (k × k))) (a b : s)
    (Ω : Type) [Field Ω] [IsAlgClosed Ω]
    [Algebra (originalFieldGeometricScheme k κ s).functionField Ω]
    [IsAlgClosure (originalFieldGeometricScheme k κ s).functionField Ω]
    (α : Gal(κ/k)) (hα : RationalConfigurationKummerLabel k κ s Ω α)
    (m : ℤ) (n : ℕ+)
    (u : Pic0.openKummerUnits k (RatFunc k)
      ((projectiveLineRatFuncModel k).openBoundaryPlaces (rationalConfigurationOpen s).ι) n)
    (hgeom : ∀ P : Place κ (RatFunc κ),
      P.ord (algebraMap (RatFunc k) (RatFunc κ) (u.val : RatFunc k)) =
        m * ((if P = (rationalConfigurationBoundaryPlace k κ s a).val then 1 else 0) -
          (if P = (rationalConfigurationBoundaryPlace k κ s b).val then 1 else 0)))
    (W : FiniteEtale (rationalConfigurationOpen s : Scheme))
    (ts : Torsor (rootsOfUnity (n : ℕ) κ)
      ((fiber (rationalConfigurationArithmeticBasePoint k κ s Ω)).obj W)) :
    let X : Scheme := (rationalConfigurationOpen s : Scheme)
    let : Algebra X.functionField Ω := rationalConfigurationOriginalAmbientAlgebra k κ s Ω
    let : Algebra (RatFunc k) Ω := rationalConfigurationArithmeticAmbientAlgebra k κ s Ω
    let : Algebra κ Ω := rationalConfigurationConstantAmbientAlgebra k κ s Ω
    let : IsSepClosure X.functionField Ω :=
      (rationalConfigurationOriginalField_suppliers k κ s Ω).2.2.2.2.1
    let xi := rationalConfigurationArithmeticBasePoint k κ s Ω
    let q := arithmeticFundamentalGroupHom k κ ((rationalConfigurationOpen s).ι ≫ π k 1) xi
    ArithmeticFiberRootCoordinate κ X Ω (n : ℕ) W xi
      (algebraMap (RatFunc k) Ω (u.val : RatFunc k)) (algebraMap κ Ω) ts →
    ∀ (c : s), c ≠ a → c ≠ b →
      let p := rationalConfigurationBoundaryPlace k κ s c
      let V := (rationalConfiguration_every_boundaryPlace_exists_rationalPlace k κ s p).choose
      let hV : V.IsRational :=
        (rationalConfiguration_every_boundaryPlace_exists_rationalPlace k κ s p).choose_spec.1
      ∃ hu0 : V.ord (u.val : RatFunc k) = 0,
      ∃ S : (fiber xi).obj W → κ,
        (∀ y, S y ^ (n : ℕ) = algebraMap k κ (V.ordZeroValue hV u.val hu0 : k)) ∧
        (∀ (ζ : rootsOfUnity (n : ℕ) κ) y,
          S (ts.toMulAction.toSMul.smul ζ y) = α (ζ.val : κ) * S y) ∧
        ∀ (γ : rationalConfigurationArithmeticGroup k κ s Ω),
          γ ∈ rationalConfigurationChosenDecomposition k κ s Ω p →
          ∀ y, S (γ • y) = q γ (S y) := by
  intro X originalAlgebra arithmeticAlgebra constantAlgebra originalSepClosure xi q H
  obtain ⟨eBare, hdata⟩ := bare_fixed_root_source_data_of_label k κ s Ω (n : ℕ)
    (algebraMap (RatFunc k) Ω (u.val : RatFunc k)) W ts α hα H
  intro c hca hcb
  exact bare_third_cusp_from_fixed_source k κ s a b c hca hcb Ω m n u hgeom W ts
    α eBare hdata

end AnabelianGeometry.WeightFiltration

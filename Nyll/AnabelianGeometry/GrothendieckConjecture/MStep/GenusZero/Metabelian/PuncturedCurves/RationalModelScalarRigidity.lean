/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.GrothendieckConjecture.MStep.GenusZero.Metabelian.PuncturedCurves.RationalModelRealization
public import Nyll.AnabelianGeometry.GrothendieckConjecture.MStep.GenusZero.Metabelian.PuncturedCurves.RationalModelInjectivity

/-! # Scalar rigidity on the actual rational configuration -/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open AlgebraicGeometry.ProjSpace AlgebraicGeometry.SmoothProperCurve AlgebraicCurve
open EtaleFundamentalGroups.Inertia ProCGroups ProCGroups.Abelian
open AnabelianGeometry.ArithmeticIsomorphisms

namespace AnabelianGeometry.WeightFiltration

attribute [local instance] MvPolynomial.gradedAlgebra placeBaseAmbientAlgebra placeBaseAmbientTower

variable (k : Type) [Field k] [CharZero k] [Field.FG k]
    (s : Finset (Projectivization k (k × k))) (hs : 3 ≤ s.card)

local notation "X" => rationalConfigurationGenusZeroHyperbolicCurve k s hs
local notation "f" => GenusZeroHyperbolicCurve.toBase X
local notation "U" => (pullback (specMap k (AlgebraicClosure k)) f : Scheme)

private theorem rationalConfigurationSchemeIso_eq_refl_of_preserves_closed_subgroups_ambient
    (Ω : Type) [Field Ω] [IsSepClosed Ω]
    [Algebra (U).functionField Ω] [IsAlgClosure (U).functionField Ω]
    (p : ℕ) [Fact p.Prime] (I : {J : (X).toScheme ≅ (X).toScheme // J.hom ≫ f = f}) :
    let x := (U).genericExtensionMorphism Ω ≫
      pullback.snd (specMap k (AlgebraicClosure k)) f
    let A := TopologicalAbelianization ((X).metabelianMarking x p).toMonoidHom.ker
    let a := (proPMetabelianOuterOfSchemeIso k f f I.val I.property x x p).geometricAbelianAction
    (∀ H : Subgroup A, IsClosed (H : Set A) → H.map a.toMonoidHom = H) →
      I.val = Iso.refl (X).toScheme := by
  intro x A a hAction
  let M := projectiveLineRatFuncModel (AlgebraicClosure k)
  let j : U ⟶ M.C := rationalConfigurationBaseChangeChart k (AlgebraicClosure k) s
  have : IsOpenImmersion j :=
    rationalConfigurationBaseChangeChart_isOpenImmersion k (AlgebraicClosure k) s
  have hbase : j ≫ M.toBase = pullback.fst (specMap k (AlgebraicClosure k)) f :=
    rationalConfigurationBaseChangeChart_comp_π k (AlgebraicClosure k) s
  have hthree : 3 ≤ Nat.card (M.openBoundaryPlaces j) :=
    rationalConfigurationBoundaryPlaces_card_ge_three k (AlgebraicClosure k) s hs
  let K := AlgebraicClosure k
  let F := RatFunc K
  have hj := Scheme.Hom.denseRange_of_isOpenImmersion j
  let E := M.ffEquiv.trans j.functionFieldRingEquivOfIsOpenImmersion
  let : Algebra F (U).functionField := E.toRingHom.toAlgebra
  let : CharZero (U).functionField := Algebra.charZero_of_charZero (R := F) (A := (U).functionField)
  let : Algebra F Ω := ((algebraMap (U).functionField Ω).comp E.toRingHom).toAlgebra
  let : IsScalarTower F (U).functionField Ω := IsScalarTower.of_algebraMap_eq' rfl
  let : Algebra.IsIntegral F (U).functionField := by
    refine ⟨fun z => ?_⟩
    obtain ⟨t, rfl⟩ := E.surjective z
    exact isIntegral_algebraMap (x := t)
  let : IsAlgClosure F Ω := IsAlgClosure.ofAlgebraic F (U).functionField Ω
  let : IsAlgClosed Ω := IsAlgClosure.isAlgClosed (R := (U).functionField) (K := Ω)
  let : Algebra K Ω := ((algebraMap F Ω).comp (algebraMap K F)).toAlgebra
  let : IsScalarTower K F Ω := IsScalarTower.of_algebraMap_eq' rfl
  let valuationScalar (A : ValuationSubring F) : SMul A F :=
    (inferInstance : Algebra A F).toSMul
  let : ∀ v : M.openBoundaryPlaces j, Algebra v.val.toValuationSubring Ω := fun _ => inferInstance
  let : ∀ v : M.openBoundaryPlaces j, IsScalarTower v.val.toValuationSubring F Ω :=
    fun _ => IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let : ∀ v : M.openBoundaryPlaces j, IsScalarTower K v.val.toValuationSubring Ω := by
    intro v
    apply IsScalarTower.of_algebraMap_eq
    intro t
    exact IsScalarTower.algebraMap_apply K F Ω t
  let Q := M.boundaryNormalizationPrimes (Ω := Ω) j
  exact schemeIso_eq_refl_of_proPMetabelianAbelianAction_preserves_closed_subgroups
    k f M j hj hbase rfl Q hthree I.val I.property p hAction

/-- A split rational curve automorphism that preserves the closed subgroups
of the geometric abelianization fixes every omitted point. -/
theorem rationalConfigurationSchemeIso_eq_refl_of_preserves_closed_subgroups
    (p : ℕ) [Fact p.Prime] (I : {J : (X).toScheme ≅ (X).toScheme // J.hom ≫ f = f}) :
    let x := (U).genericExtensionMorphism (AlgebraicClosure (U).functionField) ≫
      pullback.snd (specMap k (AlgebraicClosure k)) f
    let A := TopologicalAbelianization ((X).metabelianMarking x p).toMonoidHom.ker
    let a := (proPMetabelianOuterOfSchemeIso k f f I.val I.property x x p).geometricAbelianAction
    (∀ H : Subgroup A, IsClosed (H : Set A) → H.map a.toMonoidHom = H) →
      I.val = Iso.refl (X).toScheme :=
  rationalConfigurationSchemeIso_eq_refl_of_preserves_closed_subgroups_ambient
    k s hs (AlgebraicClosure (U).functionField) p I

end AnabelianGeometry.WeightFiltration

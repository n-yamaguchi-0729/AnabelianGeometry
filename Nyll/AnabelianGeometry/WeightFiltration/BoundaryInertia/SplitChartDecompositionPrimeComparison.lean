module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AnabelianGeometry.WeightFiltration.NativeRationalPrimeNormalizer
public import Nyll.AnabelianGeometry.WeightFiltration.RationalConfigurations.BareRationalCuspDecomposition
public import Nyll.EtaleFundamentalGroups.GeometricFiber.MatchedFiberArithmeticCoverTransport

/-! # Actual decomposition at any original prime of the named chart cusp -/

public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale AlgebraicCurve
open AlgebraicGeometry.ProjSpace SchemeTheory EtaleFundamentalGroups.Inertia
open scoped RatFunc Pointwise

namespace AnabelianGeometry.WeightFiltration

attribute [local instance] MvPolynomial.gradedAlgebra Polynomial.algebra
  rationalConfigurationGeometricFieldAlgebra rationalConfigurationGeometricConstantAlgebra
  rationalConfigurationGeometricField_scalarTower RatFunc.algebraSMul
  placeBaseAmbientAlgebra placeBaseAmbientTower placeConstantAmbientTower
  normalizationCommAlgGaloisAction

private theorem subgroup_at_exact_point
    {X : Scheme} [ConnectedSpace X] {Ω : Type} [Field Ω] [IsSepClosed Ω]
    (x y : Spec (.of Ω) ⟶ X) (h : x = y) (D : Subgroup π₁ᵉᵗ(x)) :
    D.map (pointedFundamentalGroupHom (𝟙 X) x y ((Category.comp_id x).trans h)).toMonoidHom =
      decompositionSubgroupAtEqualPoint h D := by
  subst y
  rw [pointedFundamentalGroupHom_id]
  exact D.map_id

private theorem subgroup_map_conj_under_hom
    {G H : Type*} [Group G] [Group H] (D : Subgroup G) (f : G →* H) (c : G) :
    (D.map (MulAut.conj c).toMonoidHom).map f =
      (D.map f).map (MulAut.conj (f c)).toMonoidHom := by
  rw [Subgroup.map_map, Subgroup.map_map]
  apply congrArg (fun g => D.map g)
  apply MonoidHom.ext
  intro a
  change f (c * a * c⁻¹) = f c * f a * (f c)⁻¹
  rw [map_mul, map_mul, map_inv]

/-- The arithmetic field chart of the same original ambient point. -/
theorem rationalConfiguration_arithmeticRatFuncChart_point
    (k κ : Type) [Field k] [Field κ] [Algebra k κ] [Infinite k]
    (s : Finset (Projectivization k (k × k))) (Ω : Type) [Field Ω]
    [Algebra (originalFieldGeometricScheme k κ s).functionField Ω] :
    let : Algebra (RatFunc k) Ω := rationalConfigurationArithmeticAmbientAlgebra k κ s Ω
    ξ (RatFunc k) Ω ≫ rationalConfigurationArithmeticGenericPoint k s =
      rationalConfigurationArithmeticBasePoint k κ s Ω := by
  intro arithmeticAmbient
  let U := originalFieldGeometricScheme k κ s
  let b : U ⟶ (rationalConfigurationOpen s : Scheme) :=
    Limits.pullback.snd (Spec.map (CommRingCat.ofHom (algebraMap k κ)))
      ((rationalConfigurationOpen s).ι ≫ π k 1)
  let : Algebra (RatFunc κ) Ω := rationalConfigurationGeometricAmbientAlgebra k κ s Ω
  let : IsScalarTower (RatFunc k) (RatFunc κ) Ω :=
    IsScalarTower.of_algebraMap_eq' rfl
  have hG := rationalConfigurationGenericPoint_hchartpoint k κ s (Ω := Ω)
  have hA := rationalConfigurationGenericPoint_hpoint k κ s (Ω := Ω)
  calc
    _ = (ξ (RatFunc κ) Ω ≫ rationalConfigurationGeometricGenericPoint k κ s) ≫ b := hA.symm
    _ = (U.genericExtensionMorphism Ω ≫ 𝟙 U) ≫ b := congrArg (· ≫ b) hG.symm
    _ = _ := congrArg (· ≫ b) (Category.comp_id _)

/-- The arithmetic chart prime selected by the native cover has the original
cusp decomposition class, with a conjugator in the geometric kernel. -/
theorem rationalConfiguration_chartDecomposition_geometric_conjugate
    (k κ : Type) [Field k] [CharZero k] [Field.FG k]
    [Field κ] [CharZero κ] [IsAlgClosed κ] [Algebra k κ] [IsAlgClosure k κ]
    (s : Finset (Projectivization k (k × k)))
    (Ω : Type) [Field Ω] [IsAlgClosed Ω]
    [Algebra (originalFieldGeometricScheme k κ s).functionField Ω]
    [IsAlgClosure (originalFieldGeometricScheme k κ s).functionField Ω]
    (p : (projectiveLineRatFuncModel κ).openBoundaryPlaces
      (rationalConfigurationBaseChangeChart k κ s)) :
    let V := (rationalConfiguration_every_boundaryPlace_exists_rationalPlace k κ s p).choose
    let : Algebra (RatFunc k) Ω := rationalConfigurationArithmeticAmbientAlgebra k κ s Ω
    let jarith := rationalConfigurationArithmeticGenericPoint k s
    let x := ξ (RatFunc k) Ω ≫ jarith
    let y := rationalConfigurationArithmeticBasePoint k κ s Ω
    let f := (rationalConfigurationOpen s).ι ≫ π k 1
    ∀ (h : x = y) (Q : Ideal (normalizationCommAlgCat V.toValuationSubring Ω)),
      Q.IsMaximal →
      let : IsSepClosure (RatFunc k) Ω := by
        let : IsAlgClosure (RatFunc k) Ω :=
          rationalConfigurationAmbient_isAlgClosure_arithmetic k κ s Ω
        infer_instance
      let m := (fieldSourceAbsoluteGaloisHom (RatFunc k) Ω jarith).toMonoidHom
      let t := pointedFundamentalGroupHom (𝟙 (rationalConfigurationOpen s : Scheme)) x y
        ((Category.comp_id x).trans h)
      ∃ c : π₁ᵉᵗ(y), arithmeticFundamentalGroupHom k κ f y c = 1 ∧
        ((MulAction.stabilizer Gal(Ω/RatFunc k) Q).map m).map t.toMonoidHom =
          (rationalConfigurationChosenDecomposition k κ s Ω p).map
            (MulAut.conj c).toMonoidHom := by
  intro V aF jarith x y f h Q hQ sepF m t
  let : Q.IsMaximal := hQ
  let U := originalFieldGeometricScheme k κ s
  let M := projectiveLineRatFuncModel κ
  let j : U ⟶ M.C := rationalConfigurationBaseChangeChart k κ s
  let : IsOpenImmersion j := rationalConfigurationBaseChangeChart_isOpenImmersion k κ s
  let : Algebra (RatFunc κ) Ω := rationalConfigurationGeometricAmbientAlgebra k κ s Ω
  let : Algebra κ Ω := rationalConfigurationConstantAmbientAlgebra k κ s Ω
  let : Algebra k Ω := rationalConfigurationBaseAmbientAlgebra k κ s Ω
  obtain ⟨hκU, hκF, hkU, hBaseField, hkκ, hkF⟩ :=
    rationalConfigurationAmbient_scalarTowers k κ s Ω
  let : IsScalarTower (RatFunc κ) U.functionField Ω := hκU
  let : IsScalarTower κ (RatFunc κ) Ω := hκF
  let : IsScalarTower κ U.functionField Ω := hkU
  let : IsScalarTower (RatFunc k) (RatFunc κ) Ω := hBaseField
  let : IsScalarTower k κ Ω := hkκ
  let : IsScalarTower k (RatFunc k) Ω := hkF
  let : IsAlgClosure (RatFunc κ) Ω :=
    rationalConfigurationAmbient_isAlgClosure_geometric k κ s Ω
  let : IsSepClosure (RatFunc κ) Ω := inferInstance
  have hV : V.IsRational :=
    (rationalConfiguration_every_boundaryPlace_exists_rationalPlace k κ s p).choose_spec.1
  have hord : ∀ a : RatFunc k, p.val.ord (algebraMap (RatFunc k) (RatFunc κ) a) = V.ord a :=
    (rationalConfiguration_every_boundaryPlace_exists_rationalPlace k κ s p).choose_spec.2
  let E := ratFuncRationalPlaceNormalizationEquiv V hV p.val hord (Ω := Ω)
  let Q₀ := M.boundaryNormalizationPrimes (Ω := Ω) j p
  let Qa : Ideal (normalizationCommAlgCat V.toValuationSubring Ω) := Q₀.comap E.symm.toRingHom
  let : Qa.IsMaximal :=
    Ideal.comap_isMaximal_of_surjective E.symm.toRingHom E.symm.surjective
      (H := (inferInstance : Q₀.IsMaximal))
  let D := (MulAction.stabilizer Gal(Ω/RatFunc k) Qa).map m
  have hbase : x ≫ f = ξ k Ω := rationalConfigurationGenericPoint_hbasearith k s
  obtain ⟨c, hc, _, hD⟩ := rationalPlace_nativePeripheralImages_geometric_conjugate
    k κ (RatFunc k) Ω V hV f jarith hbase Qa Q
  have hc' : arithmeticFundamentalGroupHom k κ f y (t c) = 1 := by
    have hc₀ := arithmeticFundamentalGroupHom_pointed_comp k κ
      (𝟙 (rationalConfigurationOpen s : Scheme)) f x y ((Category.comp_id x).trans h) c
    rw [Category.id_comp] at hc₀
    exact hc₀.trans hc
  let S := MulAction.stabilizer Gal(Ω/RatFunc k) Qa
  have hRange : (m.comp
      (normalizationDecompositionInclusion V.toValuationSubring (RatFunc k) Ω Qa)).range = D :=
    (MonoidHom.range_comp m S.subtype).trans (congrArg (fun T => T.map m) S.range_subtype)
  have hChosen : D.map t.toMonoidHom = rationalConfigurationChosenDecomposition k κ s Ω p := by
    rw [subgroup_at_exact_point x y h D, ← hRange]
    rfl
  refine ⟨t c, hc', ?_⟩
  exact (congrArg (fun D' => D'.map t.toMonoidHom) hD).trans
    ((subgroup_map_conj_under_hom D t.toMonoidHom c).trans
      (congrArg (fun D' => D'.map (MulAut.conj (t c)).toMonoidHom) hChosen))

end AnabelianGeometry.WeightFiltration

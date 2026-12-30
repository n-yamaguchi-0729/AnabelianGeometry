/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.ConstantCovers.ConstantCoverNormalizationDecomposition
public import Nyll.EtaleFundamentalGroups.Inertia.NormalizationPointRationality
public import Nyll.EtaleFundamentalGroups.Inertia.NormalizationPointArithmeticImage
public import Nyll.GaloisCohomology.Topology.OpenConstantField
public import Nyll.SchemeTheory.LocalGeometry.SmoothnessDefect

/-!
# Rational points on the original finite constant cover

Restrict the constants to a subgroup contained in the arithmetic image of
the original decomposition group. The actual covering-field decomposition
then supplies every arithmetic label. One closure embedding is chosen over
the canonical covering-field embedding, and the original normalization
residue constructs a rational point with exactly the transported base point.
This allows both points with equal original decomposition groups to be made
rational on the same actual constant cover.
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open EtaleFundamentalGroups EtaleFundamentalGroups.Inertia ProCGroups.Abelian NeronModelInfra

namespace AnabelianGeometry.FiniteField.ArithmeticSection

variable (k κ Ω : Type u) [Field k] [Finite k] [Field κ] [Field Ω]
  [Algebra k κ] [IsSepClosure k κ] [IsSepClosed κ] [IsAlgClosed κ]
  {X U : Scheme.{u}} [IsIntegral X] [IsNormalIntegral X]
  [IsIntegral U] [IsNormalIntegral U] [IsLocallyNoetherian U]
  [Algebra U.functionField Ω] [IsSepClosure U.functionField Ω] [IsSepClosed Ω]
  (c : X ⟶ Spec (.of k)) [IsProper c] [GeometricallyConnected c]
  (j : U ⟶ X) [IsOpenImmersion j] [GeometricallyConnected (j ≫ c)]
  (E : IntermediateField k κ) [IsSepClosure E κ]
  [IsFiniteEtale (Spec.map (CommRingCat.ofHom (algebraMap k E)))]
  (G : OpenSubgroup Gal(κ/k)) (hfix : E.fixingSubgroup = G.toSubgroup)
  (a : G ≃ₜ* Gal(κ/E))
  (ha : ∀ (σ : G) (x : κ), a σ x = (σ : Gal(κ/k)) x)

local notation "π" => arithmeticFundamentalGroupHom k κ (j ≫ c) (U.genericExtensionMorphism Ω)
local notation "W" => CategoryTheory.Functor.obj (pullback (j ≫ c)) (originalConstantFieldCover k E)
local notation "jE" => constantBaseChangeOpen k E c j
local notation "cE" => constantBaseChangeCompactificationStructure k E c

include hfix a ha in
/-- Every closed original point whose arithmetic decomposition image contains
the chosen constant subgroup gives a rational point of that actual constant
cover. The point is the original normalization point transported through the
same generic field, not an unrelated rational point of the curve. -/
theorem exists_constantCover_rationalPoint_of_normalization_arithmetic_image
    (z : (U.genericExtensionMorphism Ω ≫ j).normalization)
    (hclosed : IsClosed {(U.genericExtensionMorphism Ω ≫ j).fromNormalization z})
    (hG : G.toSubgroup ≤
      (MulAction.stabilizer (ArithmeticFirstQuotient (π).toMonoidHom.ker)
        (firstCoverNormalizationPointMk j Ω π z)).map
          (arithmeticFirstProjection π).toMonoidHom) :
    let := constantCoverGenericFieldAlgebra k κ Ω (j ≫ c) E
    ∃ y : SchemeHomOver (𝟙 (Spec (.of E))) cE,
      y.val (IsLocalRing.closedPoint E) =
        ((W).left.genericExtensionMorphism Ω ≫ jE).fromNormalization
          ((constantCoverAbsoluteNormalizationIso k κ Ω c j E).hom z) := by
  intro instLΩ
  let : Algebra U.functionField (W).left.functionField := finiteEtaleFunctionFieldAlgebra W
  have : IsScalarTower U.functionField (W).left.functionField Ω :=
    constantCover_genericField_isScalarTower k κ Ω (j ≫ c) E
  have : IsSepClosure (W).left.functionField Ω := constantCover_isSepClosure k κ Ω (j ≫ c) E
  let : Algebra E (W).left.functionField := stalkAlgebra (jE ≫ cE) (genericPoint (W).left)
  let aEκ : Algebra E κ := inferInstance
  let : SMul E κ := aEκ.toSMul
  let aEΩ : Algebra E Ω :=
    ((algebraMap (W).left.functionField Ω).comp
      (algebraMap E (W).left.functionField)).toAlgebra
  let : SMul E Ω := aEΩ.toSMul
  have : IsScalarTower E (W).left.functionField Ω := IsScalarTower.of_algebraMap_eq' rfl
  let α : κ →ₐ[E] Ω := IsSepClosed.lift (K := E) (L := κ) (M := Ω)
  let : Algebra κ Ω := α.toRingHom.toAlgebra
  have : IsScalarTower E κ Ω := IsScalarTower.of_algebraMap_eq fun x => (α.commutes x).symm
  have : IsAlgClosure E κ := ⟨inferInstance, inferInstance⟩
  have hbase : (W).left.fromSpecStalk (genericPoint (W).left) ≫ (jE ≫ cE) =
      Spec.algebraMap E (W).left.functionField :=
    fromSpecStalk_comp_eq_specMap_algebraMap_stalkAlgebra (jE ≫ cE) (genericPoint (W).left)
  let f := U.genericExtensionMorphism Ω ≫ j
  let p := (W).left.genericExtensionMorphism Ω ≫ jE
  have : QuasiCompact f := quasiCompact_of_noetherianSpace_source f
  have : QuasiSeparated f := QuasiSeparated.of_quasiSeparatedSpace f
  have : QuasiCompact p := quasiCompact_of_noetherianSpace_source p
  have : QuasiSeparated p := QuasiSeparated.of_quasiSeparatedSpace p
  let b := ((pullback c).obj (originalConstantFieldCover k E)).hom
  have hfactor : p ≫ b = f := by
    change ((W).left.genericExtensionMorphism Ω ≫ jE) ≫ b = _
    rw [Category.assoc, constantBaseChangeOpen_original, ← Category.assoc,
      constantCover_genericPoint_comp]
  have hclosedE : IsClosed ({(p.fromNormalization
      ((constantCoverAbsoluteNormalizationIso k κ Ω c j E).hom z))} : Set _) :=
    (finiteTargetNormalizationIso_closed_base_iff f p b hfactor z).mp hclosed
  let _ := openGenericNormalizationPointAction jE Ω
  have hlifts : ∀ σ : Gal(κ/E), ∃ τ : Gal(Ω/(W).left.functionField),
      τ ∈ MulAction.stabilizer Gal(Ω/(W).left.functionField)
          ((constantCoverAbsoluteNormalizationIso k κ Ω c j E).hom z) ∧
        arithmeticFundamentalGroupHom E κ (jE ≫ cE) ((W).left.genericExtensionMorphism Ω)
          (absoluteGenericGaloisToFundamentalGroup (W).left Ω τ) = σ := by
    intro σ
    obtain ⟨τ, hτ, hlabel⟩ := exists_constantCoverDecomposition_arithmetic_lift
      k κ Ω c j E G hfix a ha z hG σ
    refine ⟨τ, hτ, ?_⟩
    rw [constantBaseChangeOpen_structure]
    exact hlabel
  exact exists_rationalPoint_of_normalization_arithmetic_lifts E κ Ω cE jE hbase
    ((constantCoverAbsoluteNormalizationIso k κ Ω c j E).hom z) hclosedE hlifts

include hfix a ha in
/-- Equal original decomposition groups become rational at both transported
points on the same actual finite constant cover, retaining both original
normalization-point images. -/
theorem exists_constantCover_rationalPoints_of_stabilizer_eq
    (z z' : (U.genericExtensionMorphism Ω ≫ j).normalization)
    (hz : IsClosed {(U.genericExtensionMorphism Ω ≫ j).fromNormalization z})
    (hz' : IsClosed {(U.genericExtensionMorphism Ω ≫ j).fromNormalization z'})
    (hD : MulAction.stabilizer (ArithmeticFirstQuotient (π).toMonoidHom.ker)
        (firstCoverNormalizationPointMk j Ω π z) =
      MulAction.stabilizer (ArithmeticFirstQuotient (π).toMonoidHom.ker)
        (firstCoverNormalizationPointMk j Ω π z'))
    (hG : G.toSubgroup ≤
      (MulAction.stabilizer (ArithmeticFirstQuotient (π).toMonoidHom.ker)
        (firstCoverNormalizationPointMk j Ω π z)).map
          (arithmeticFirstProjection π).toMonoidHom) :
    let := constantCoverGenericFieldAlgebra k κ Ω (j ≫ c) E
    ∃ y y' : SchemeHomOver (𝟙 (Spec (.of E))) cE,
      y.val (IsLocalRing.closedPoint E) =
        ((W).left.genericExtensionMorphism Ω ≫ jE).fromNormalization
          ((constantCoverAbsoluteNormalizationIso k κ Ω c j E).hom z) ∧
      y'.val (IsLocalRing.closedPoint E) =
        ((W).left.genericExtensionMorphism Ω ≫ jE).fromNormalization
          ((constantCoverAbsoluteNormalizationIso k κ Ω c j E).hom z') := by
  intro instLΩ
  have hG' : G.toSubgroup ≤
      (MulAction.stabilizer (ArithmeticFirstQuotient (π).toMonoidHom.ker)
        (firstCoverNormalizationPointMk j Ω π z')).map
          (arithmeticFirstProjection π).toMonoidHom := by
    rw [← hD]
    exact hG
  obtain ⟨y, hy⟩ := exists_constantCover_rationalPoint_of_normalization_arithmetic_image
    k κ Ω c j E G hfix a ha z hz hG
  obtain ⟨y', hy'⟩ := exists_constantCover_rationalPoint_of_normalization_arithmetic_image
    k κ Ω c j E G hfix a ha z' hz' hG'
  exact ⟨y, y', hy, hy'⟩

/-- The original closed points and equality of their actual first-cover
stabilizers supply a finite constant extension on which both transported
points are rational. The field is chosen from the actual arithmetic image;
neither a finite constant subgroup nor either rational point is an input. -/
theorem exists_finiteConstantCover_rationalPoints_of_stabilizer_eq
    (z z' : (U.genericExtensionMorphism Ω ≫ j).normalization)
    (hz : IsClosed {(U.genericExtensionMorphism Ω ≫ j).fromNormalization z})
    (hz' : IsClosed {(U.genericExtensionMorphism Ω ≫ j).fromNormalization z'})
    (hD : MulAction.stabilizer (ArithmeticFirstQuotient (π).toMonoidHom.ker)
        (firstCoverNormalizationPointMk j Ω π z) =
      MulAction.stabilizer (ArithmeticFirstQuotient (π).toMonoidHom.ker)
        (firstCoverNormalizationPointMk j Ω π z')) :
    ∃ (E : IntermediateField k κ) (hfin : FiniteDimensional k E),
      let : FiniteDimensional k E := hfin
      let : IsFiniteEtale (Spec.map (CommRingCat.ofHom (algebraMap k E))) :=
        constantField_specMap_isFiniteEtale k E
      let := constantCoverGenericFieldAlgebra k κ Ω (j ≫ c) E
      E.fixingSubgroup =
        (MulAction.stabilizer (ArithmeticFirstQuotient (π).toMonoidHom.ker)
          (firstCoverNormalizationPointMk j Ω π z)).map
            (arithmeticFirstProjection π).toMonoidHom ∧
      ∃ y y' : SchemeHomOver (𝟙 (Spec (.of E)))
          (constantBaseChangeCompactificationStructure k E c),
        y.val (IsLocalRing.closedPoint E) =
          (((pullback (j ≫ c)).obj (originalConstantFieldCover k E)).left.genericExtensionMorphism
              Ω ≫
            constantBaseChangeOpen k E c j).fromNormalization
              ((constantCoverAbsoluteNormalizationIso k κ Ω c j E).hom z) ∧
        y'.val (IsLocalRing.closedPoint E) =
          (((pullback (j ≫ c)).obj (originalConstantFieldCover k E)).left.genericExtensionMorphism
              Ω ≫
            constantBaseChangeOpen k E c j).fromNormalization
              ((constantCoverAbsoluteNormalizationIso k κ Ω c j E).hom z') := by
  let D := MulAction.stabilizer (ArithmeticFirstQuotient (π).toMonoidHom.ker)
    (firstCoverNormalizationPointMk j Ω π z)
  let G : OpenSubgroup Gal(κ/k) :=
    ⟨D.map (arithmeticFirstProjection π).toMonoidHom,
      firstCoverNormalizationPoint_arithmeticImage_isOpen k κ Ω c j z hz⟩
  obtain ⟨E, hfin, hfix, a, ha⟩ :=
    KummerTheory.exists_finiteIntermediateField_openSubgroup_equiv_apply G
  refine ⟨E, hfin, ?_⟩
  intro instFinite instEtale instLΩ
  have : IsSepClosure E κ :=
    ⟨inferInstance, Algebra.isSeparable_tower_top_of_isSeparable k E κ⟩
  refine ⟨hfix, ?_⟩
  exact exists_constantCover_rationalPoints_of_stabilizer_eq
    k κ Ω c j E G hfix a ha z z' hz hz' hD le_rfl

end AnabelianGeometry.FiniteField.ArithmeticSection

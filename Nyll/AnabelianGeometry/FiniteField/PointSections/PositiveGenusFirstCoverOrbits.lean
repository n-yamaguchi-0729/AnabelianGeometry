/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.Kummer.NativePositiveGenusNormalizationSeparation
public import Nyll.AnabelianGeometry.FiniteField.ConstantCovers.ConstantCoverNormalizationRationality
public import Nyll.AnabelianGeometry.FiniteField.ConstantCovers.ConstantCoverNormalizationDecomposition
public import Nyll.AnabelianGeometry.FiniteField.ConstantCovers.CanonicalConstantCoverQuotients
public import Nyll.EtaleFundamentalGroups.Inertia.FirstCoverNormalizationPoints
public import Nyll.EtaleFundamentalGroups.Inertia.FirstCoverArithmeticLifts
public import Nyll.EtaleFundamentalGroups.Inertia.NormalizationPointArithmeticImage
public import Nyll.EtaleFundamentalGroups.Inertia.NormalizationGeometricOrbits
public import Nyll.SchemeTheory.Normalization.OpenGenericExtension
public import Nyll.GaloisCohomology.Topology.OpenConstantField
public import Nyll.AlgebraicCurves.Geometry.Curves.GeometricGenusIso
public import Nyll.AlgebraicCurves.Geometry.Curves.GeometricGenusBaseChange
public import Nyll.AlgebraicCurves.Models.Charts.IsAffineOpenMemFinsetField
public import Nyll.SchemeTheory.LocalGeometry.SmoothnessDefect
public import Mathlib.RingTheory.Finiteness.Cardinality
public import StacksFrontier.AlgebraicGeometry.Variety.GeometricIrreducibleComponents.ConnectedComponents

/-!
# Positive-genus geometric orbits of actual first-cover points

The actual arithmetic image selects a finite constant cover. Its original
decomposition action makes the transported points rational. The original
Lang cover and positive-genus Abel--Jacobi map then identify their residue
embeddings in one chosen constant closure. Native normalization transitivity
provides a geometric displacement, which returns through the original
constant-cover inclusion.
-/

@[expose] public section

universe u

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open AlgebraicGeometry.SmoothProperCurve NeronModelInfra SchemeTheory
open EtaleFundamentalGroups EtaleFundamentalGroups.Inertia ProCGroups.Abelian
open scoped Pointwise

namespace AnabelianGeometry.FiniteField

attribute [local instance] normalizationCommAlgGaloisAction

private theorem exists_geometric_displacement_of_full_arithmetic
    (k κ Ω : Type u) [Field k] [Finite k] [Field κ] [Field Ω]
    [Algebra k κ] [IsAlgClosed κ] [IsSepClosed κ] [IsSepClosure k κ]
    {X U : Scheme.{u}} [IsIntegral X] [IsNormalIntegral X]
    [IsIntegral U] [IsNormalIntegral U]
    (c : X ⟶ Spec (.of k)) [IsProper c] [SmoothOfRelativeDimension 1 c]
    [GeometricallyIntegral c] (j : U ⟶ X) [IsOpenImmersion j]
    [Algebra U.functionField Ω] [IsSepClosure U.functionField Ω] [IsSepClosed Ω]
    (x : SchemeHomOver (𝟙 (Spec (.of k))) c) (hg : 0 < SmoothProperCurve.geometricGenus k c)
    (z z' : (U.genericExtensionMorphism Ω ≫ j).normalization)
    (hz : IsClosed {(U.genericExtensionMorphism Ω ≫ j).fromNormalization z})
    (hz' : IsClosed {(U.genericExtensionMorphism Ω ≫ j).fromNormalization z'})
    (hD :
      let π := arithmeticFundamentalGroupHom k κ (j ≫ c) (U.genericExtensionMorphism Ω)
      MulAction.stabilizer (ArithmeticFirstQuotient π.toMonoidHom.ker)
          (firstCoverNormalizationPointMk j Ω π z) =
        MulAction.stabilizer (ArithmeticFirstQuotient π.toMonoidHom.ker)
          (firstCoverNormalizationPointMk j Ω π z'))
    (hlifts : let _ := openGenericNormalizationPointAction j Ω
      ∀ δ : Gal(κ/k), ∃ τ : Gal(Ω/U.functionField),
        τ ∈ MulAction.stabilizer Gal(Ω/U.functionField) z ∧
          arithmeticFundamentalGroupHom k κ (j ≫ c) (U.genericExtensionMorphism Ω)
            (absoluteGenericGaloisToFundamentalGroup U Ω τ) = δ) :
    let _ := openGenericNormalizationPointAction j Ω
    ∃ σ : Gal(Ω/U.functionField),
      arithmeticFundamentalGroupHom k κ (j ≫ c) (U.genericExtensionMorphism Ω)
          (absoluteGenericGaloisToFundamentalGroup U Ω σ) = 1 ∧
        σ • z = z' := by
  classical
  intro action
  let : Fintype k := Fintype.ofFinite k
  let F := U.functionField
  let : Algebra k F := stalkAlgebra (j ≫ c) (genericPoint U)
  let : Algebra k Ω := ((algebraMap F Ω).comp (algebraMap k F)).toAlgebra
  have : IsScalarTower k F Ω := IsScalarTower.of_algebraMap_eq' rfl
  let α : κ →ₐ[k] Ω := IsSepClosed.lift (K := k) (L := κ) (M := Ω)
  let : Algebra κ Ω := α.toRingHom.toAlgebra
  have : IsScalarTower k κ Ω := IsScalarTower.of_algebraMap_eq fun a => (α.commutes a).symm
  have : IsAlgClosure k κ := ⟨inferInstance, inferInstance⟩
  have hbase : U.fromSpecStalk (genericPoint U) ≫ (j ≫ c) = Spec.algebraMap k F :=
    fromSpecStalk_comp_eq_specMap_algebraMap_stalkAlgebra (j ≫ c) (genericPoint U)
  have hΩbase : U.genericExtensionMorphism Ω ≫ (j ≫ c) = Spec.algebraMap k Ω := by
    change (Spec.algebraMap F Ω ≫ U.fromSpecStalk (genericPoint U)) ≫ (j ≫ c) = _
    rw [Category.assoc, hbase, ← Spec.map_comp]
    rfl
  let π := arithmeticFundamentalGroupHom k κ (j ≫ c) (U.genericExtensionMorphism Ω)
  have hlabel (σ : Gal(Ω/F)) : π (absoluteGenericGaloisToFundamentalGroup U Ω σ) =
      (σ.restrictScalars k).restrictNormal κ := by
    rw [absoluteGenericGaloisToFundamentalGroup_eq_fieldSourceAbsoluteGaloisHom]
    exact fieldSource_arithmetic_restriction_of_finite_base
      k F κ Ω (j ≫ c) (U.fromSpecStalk (genericPoint U)) hΩbase σ
  let p := (U.genericExtensionMorphism Ω ≫ j).fromNormalization
  obtain ⟨V, hV, hmem⟩ := AlgebraicCurve.exists_isAffineOpen_forall_mem_of_finset_of_field
    c ({p z, p z'} : Finset X)
  have hzV : p z ∈ V := hmem _ (Finset.mem_insert_self _ _)
  have hz'V : p z' ∈ V := hmem _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  let : Nonempty V := ⟨⟨p z, hzV⟩⟩
  let R := Γ(X, V)
  let : Algebra R F := j.functionFieldAlgebraOfIsOpenImmersionAffine V
  have : IsFractionRing R F := j.functionField_isFractionRing_of_isOpenImmersionAffine V hV
  have : IsIntegrallyClosed R := IsNormalIntegral.affine_isIntegrallyClosed V hV
  let : Algebra X.functionField Ω :=
    ((algebraMap F Ω).comp j.functionFieldRingEquivOfIsOpenImmersion.toRingHom).toAlgebra
  let := X.affineExtensionAlgebra V Ω
  have : IsScalarTower R F Ω := j.functionField_isScalarTower_of_isOpenImmersionAffine V Ω
  obtain ⟨Q, hQ, -, hQmax⟩ :=
    exists_openGenericNormalizationChart_maximalPoint j Ω V hV z hzV hz
  obtain ⟨Q', hQ', -, hQ'max⟩ :=
    exists_openGenericNormalizationChart_maximalPoint j Ω V hV z' hz'V hz'
  let cR := hV.fromSpec ≫ c
  let : Algebra k R := (Spec.homEquiv cR).hom.toAlgebra
  have hcR : Spec.algebraMap k R = cR := Spec.homEquiv.symm_apply_apply cR
  have hfinite : (algebraMap k R).FiniteType := by
    have : LocallyOfFiniteType (Spec.algebraMap k R) := by
      rw [hcR]
      infer_instance
    exact HasRingHomProperty.Spec_iff.mp this
  have : Algebra.FiniteType k R := (RingHom.finiteType_algebraMap).mp hfinite
  have : IsScalarTower k R Ω := by
    apply IsScalarTower.of_algebraMap_eq'
    have he : CommRingCat.ofHom (algebraMap k Ω) =
        CommRingCat.ofHom (algebraMap k R) ≫ CommRingCat.ofHom (algebraMap R Ω) := by
      apply Spec.map_injective
      have hchart : Spec.algebraMap R Ω ≫ hV.fromSpec =
          U.genericExtensionMorphism Ω ≫ j :=
        spec_algebraMap_openGenericNormalizationChart_fromSpec j Ω V hV
      have hsquare : Spec.algebraMap k Ω = Spec.algebraMap R Ω ≫ Spec.algebraMap k R :=
        hΩbase.symm.trans
          ((congrArg (· ≫ c) hchart.symm).trans
            ((Category.assoc _ _ _).trans (congrArg (Spec.algebraMap R Ω ≫ ·) hcR.symm)))
      exact hsquare.trans (Spec.map_comp _ _).symm
    exact congrArg (fun f : CommRingCat.of k ⟶ CommRingCat.of Ω => f.hom) he
  have hgeneric : U.fromSpecStalk (genericPoint U) ≫ j =
      Spec.algebraMap R F ≫ hV.fromSpec := by
    have h := spec_algebraMap_openGenericNormalizationChart_fromSpec j F V hV
    change Spec.algebraMap R F ≫ hV.fromSpec =
      (Spec.map (CommRingCat.ofHom (algebraMap F F)) ≫
        U.fromSpecStalk (genericPoint U)) ≫ j at h
    rw [Algebra.algebraMap_self, CommRingCat.ofHom_id, Spec.map_id, Category.id_comp] at h
    exact h.symm
  have : (show Ideal (normalizationCommAlgCat R Ω) from Q.asIdeal).IsMaximal := hQmax
  have : (show Ideal (normalizationCommAlgCat R Ω) from Q'.asIdeal).IsMaximal := hQ'max
  have hFrob : FiniteField.frobeniusAlgEquivOfAlgebraic k κ ∈
      (normalizationResidueConstantField k R κ Ω Q.asIdeal).fixingSubgroup := by
    obtain ⟨τ, hτ, hτlabel⟩ := hlifts (FiniteField.frobeniusAlgEquivOfAlgebraic k κ)
    have hτQ : τ ∈ MulAction.stabilizer Gal(Ω/F)
        (openGenericNormalizationChart j Ω V hV Q) :=
      Eq.mp (congrArg (fun t => τ ∈ MulAction.stabilizer Gal(Ω/F) t) hQ.symm) hτ
    have hτrange : τ ∈ (normalizationDecompositionInclusion R F Ω Q.asIdeal).range :=
      Eq.mp (congrArg (fun H : Subgroup Gal(Ω/F) => τ ∈ H)
        (openGenericNormalizationPointAction_stabilizer j Ω V hV Q)) hτQ
    obtain ⟨d, hd⟩ := hτrange
    have hdlabel : (d.val.restrictScalars k).restrictNormal κ =
        FiniteField.frobeniusAlgEquivOfAlgebraic k κ :=
      (congrArg (fun σ : Gal(Ω/F) => (σ.restrictScalars k).restrictNormal κ) hd).trans
        ((hlabel τ).symm.trans hτlabel)
    rw [← hdlabel]
    exact normalizationDecomposition_restrict_constants_mem_fixingSubgroup k R F κ Ω Q.asIdeal d
  let stabilizer (t : (U.genericExtensionMorphism Ω ≫ j).normalization) :
      Subgroup (ArithmeticFirstQuotient π.toMonoidHom.ker) :=
    MulAction.stabilizer (ArithmeticFirstQuotient π.toMonoidHom.ker)
      (firstCoverNormalizationPointMk j Ω π t)
  have hchartD : stabilizer (openGenericNormalizationChart j Ω V hV Q) =
      stabilizer (openGenericNormalizationChart j Ω V hV Q') :=
    (congrArg stabilizer hQ).trans (hD.trans (congrArg stabilizer hQ').symm)
  have hDQ := (firstCoverNormalizationPoint_stabilizer_chart j Ω π V hV Q).symm.trans
    (hchartD.trans (firstCoverNormalizationPoint_stabilizer_chart j Ω π V hV Q'))
  let yU : SchemeHomOver (Spec.algebraMap k Ω) (j ≫ c) :=
    ⟨U.genericExtensionMorphism Ω, hΩbase⟩
  have hres := normalizationResidueConstantMap_eq_of_pointed_decompositionImage_eq_of_genus_pos
    k c x R F κ Ω hV.fromSpec hcR.symm Q.asIdeal Q'.asIdeal
    j (U.fromSpecStalk (genericPoint U)) yU rfl hgeneric hg hFrob hDQ
  obtain ⟨σ, hσ, hσQ⟩ := normalizationPrime_exists_geometric_smul_of_residue_eq
    k R F κ Ω Q Q' hres
  refine ⟨σ, (hlabel σ).trans hσ, ?_⟩
  have hchart := (openGenericNormalizationChart_smul j Ω V hV σ Q).symm
  have hchartPoint := congrArg
    (fun t : PrimeSpectrum (normalizationCommAlgCat R Ω) =>
      openGenericNormalizationChart j Ω V hV t) hσQ
  exact (congrArg (fun t => σ • t) hQ.symm).trans
    (hchart.trans (hchartPoint.trans hQ'))

open ArithmeticSection

attribute [local instance] genericCompositeQuasiCompact genericCompositeQuasiSeparated

/-- Equal stabilizers of arbitrary closed actual first-cover points on a
positive-genus curve have the same actual geometric normalization orbit.
The finite constant field, its rational point, the Frobenius lift, the
common affine chart and the residue comparison are all constructed from
the original data. No rationality or coefficient-separation hypothesis is
added to the original closed-point statement. -/
theorem firstCoverGeometricNormalizationOrbit_eq_of_stabilizer_eq_of_genus_pos
    (k κ Ω : Type u) [Field k] [Finite k] [Field κ] [Field Ω]
    [Algebra k κ] [IsAlgClosed κ] [IsSepClosed κ] [IsSepClosure k κ]
    {X U : Scheme.{u}} [IsIntegral X] [IsNormalIntegral X]
    [IsIntegral U] [IsNormalIntegral U] [IsLocallyNoetherian U]
    (c : X ⟶ Spec (.of k)) [IsProper c] [SmoothOfRelativeDimension 1 c]
    [GeometricallyIntegral c] (j : U ⟶ X) [IsOpenImmersion j]
    [GeometricallyConnected (j ≫ c)]
    [Algebra U.functionField Ω] [IsSepClosure U.functionField Ω] [IsSepClosed Ω]
    (hg : 0 < SmoothProperCurve.geometricGenus k c)
    (z z' : (U.genericExtensionMorphism Ω ≫ j).normalization)
    (hz : IsClosed {(U.genericExtensionMorphism Ω ≫ j).fromNormalization z})
    (hz' : IsClosed {(U.genericExtensionMorphism Ω ≫ j).fromNormalization z'})
    (hD :
      let π := arithmeticFundamentalGroupHom k κ (j ≫ c) (U.genericExtensionMorphism Ω)
      MulAction.stabilizer (ArithmeticFirstQuotient π.toMonoidHom.ker)
          (firstCoverNormalizationPointMk j Ω π z) =
        MulAction.stabilizer (ArithmeticFirstQuotient π.toMonoidHom.ker)
          (firstCoverNormalizationPointMk j Ω π z')) :
    let π := arithmeticFundamentalGroupHom k κ (j ≫ c) (U.genericExtensionMorphism Ω)
    firstCoverGeometricNormalizationOrbit j Ω π (firstCoverNormalizationPointMk j Ω π z) =
      firstCoverGeometricNormalizationOrbit j Ω π (firstCoverNormalizationPointMk j Ω π z') := by
  intro π
  have : GeometricallyConnected c :=
    AlgebraicGeometry.geometricallyConnected_of_geometricallyIrreducible c
  let D := MulAction.stabilizer (ArithmeticFirstQuotient π.toMonoidHom.ker)
    (firstCoverNormalizationPointMk j Ω π z)
  let G : OpenSubgroup Gal(κ/k) :=
    ⟨D.map (arithmeticFirstProjection π).toMonoidHom,
      firstCoverNormalizationPoint_arithmeticImage_isOpen k κ Ω c j z hz⟩
  obtain ⟨E, hfin, hfix, a, ha⟩ :=
    KummerTheory.exists_finiteIntermediateField_openSubgroup_equiv_apply G
  have : FiniteDimensional k E := hfin
  have : Finite E := Module.finite_of_finite k
  have : IsFiniteEtale (Spec.map (CommRingCat.ofHom (algebraMap k E))) :=
    constantField_specMap_isFiniteEtale k E
  have : IsSepClosure E κ :=
    ⟨inferInstance, Algebra.isSeparable_tower_top_of_isSeparable k E κ⟩
  let : Fintype E := Fintype.ofFinite E
  let W := (AlgebraicGeometry.FiniteEtale.pullback (j ≫ c)).obj (originalConstantFieldCover k E)
  have : CategoryTheory.PreGaloisCategory.IsConnected W :=
    constantCover_isConnected k E (j ≫ c)
  have : IsIntegral (Limits.pullback (originalConstantFieldCover k E).hom (j ≫ c)) :=
    isIntegral_left_of_isConnected_finiteEtale W
  have : IsNormalIntegral (Limits.pullback (originalConstantFieldCover k E).hom (j ≫ c)) :=
    isNormalIntegral_left_of_isConnected_finiteEtale W
  let cE := constantBaseChangeCompactificationStructure k E c
  have : GeometricallyIntegral cE :=
    inferInstanceAs (GeometricallyIntegral
      (Limits.pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap k E))) c))
  have : SmoothOfRelativeDimension 1 cE :=
    inferInstanceAs (SmoothOfRelativeDimension 1
      (Limits.pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap k E))) c))
  let jE := constantBaseChangeOpen k E c j
  let fE := Limits.pullback.fst (originalConstantFieldCover k E).hom (j ≫ c)
  have hstructure : jE ≫ cE = fE := constantBaseChangeOpen_structure k E c j
  let : Algebra U.functionField W.left.functionField := finiteEtaleFunctionFieldAlgebra W
  let instLΩ : Algebra W.left.functionField Ω :=
    constantCoverGenericFieldAlgebra k κ Ω (j ≫ c) E
  have : IsScalarTower U.functionField W.left.functionField Ω :=
    constantCover_genericField_isScalarTower k κ Ω (j ≫ c) E
  have : IsSepClosure W.left.functionField Ω := constantCover_isSepClosure k κ Ω (j ≫ c) E
  let πE := arithmeticFundamentalGroupHom E κ fE (W.left.genericExtensionMorphism Ω)
  have hπE : arithmeticFundamentalGroupHom E κ (jE ≫ cE)
      (W.left.genericExtensionMorphism Ω) = πE :=
    congrArg (fun f : W.left ⟶ Spec (.of E) =>
      arithmeticFundamentalGroupHom E κ f (W.left.genericExtensionMorphism Ω)) hstructure
  let : MulAction (ArithmeticFirstQuotient πE.toMonoidHom.ker)
      (FirstCoverNormalizationPoint (U := W.left) jE Ω πE) :=
    firstCoverNormalizationPointAction (U := W.left) jE Ω πE
  let eN := constantCoverAbsoluteNormalizationIso k κ Ω c j E
  let _ := openGenericNormalizationPointAction j Ω
  let _ := openGenericNormalizationPointAction jE Ω
  obtain ⟨x, -⟩ := exists_constantCover_rationalPoint_of_normalization_arithmetic_image
    k κ Ω c j E G hfix a ha z hz le_rfl
  let b := (originalConstantFieldCover k E).hom
  let eC := pullbackSymmetry b c
  have hsymmetry : eC.hom ≫ baseChange k c E = cE :=
    pullbackSymmetry_hom_comp_snd b c
  let xstd : SchemeHomOver (𝟙 (Spec (.of E))) (baseChange k c E) :=
    ⟨x.val ≫ eC.hom, (Category.assoc x.val eC.hom (baseChange k c E)).trans
      ((congrArg (x.val ≫ ·) hsymmetry).trans x.property)⟩
  have hgenus : SmoothProperCurve.geometricGenus E cE = SmoothProperCurve.geometricGenus k c :=
    (geometricGenus_eq_of_iso E cE (baseChange k c E) eC hsymmetry).trans
      (geometricGenus_baseChange_of_finite_of_section k c E xstd)
  have hgE : 0 < SmoothProperCurve.geometricGenus E cE := by
    rw [hgenus]
    exact hg
  let f := U.genericExtensionMorphism Ω ≫ j
  let p := W.left.genericExtensionMorphism Ω ≫ jE
  let bX := ((AlgebraicGeometry.FiniteEtale.pullback c).obj (originalConstantFieldCover k E)).hom
  have hfactor : p ≫ bX = f := by
    change (W.left.genericExtensionMorphism Ω ≫ jE) ≫ bX = _
    rw [Category.assoc, constantBaseChangeOpen_original, ← Category.assoc,
      constantCover_genericPoint_comp]
  have hzE : IsClosed {p.fromNormalization (eN.hom z)} :=
    (finiteTargetNormalizationIso_closed_base_iff f p bX hfactor z).mp hz
  have hz'E : IsClosed {p.fromNormalization (eN.hom z')} :=
    (finiteTargetNormalizationIso_closed_base_iff f p bX hfactor z').mp hz'
  let φ : ArithmeticFirstQuotient πE.toMonoidHom.ker ≃ₜ*
      arithmeticPreimage (arithmeticFirstProjection π) G :=
    constantCoverGenericFirstQuotientEquiv k κ Ω (j ≫ c) E G hfix a ha
  have hDE : MulAction.stabilizer (ArithmeticFirstQuotient πE.toMonoidHom.ker)
        (firstCoverNormalizationPointMk jE Ω πE (eN.hom z)) =
      MulAction.stabilizer (ArithmeticFirstQuotient πE.toMonoidHom.ker)
        (firstCoverNormalizationPointMk jE Ω πE (eN.hom z')) := by
    let ι := (arithmeticPreimage (arithmeticFirstProjection π) G).toSubgroup.subtype.comp
      φ.toMonoidHom
    have hleft := constantCoverFirstNormalizationPoint_stabilizer k κ Ω c j E G hfix a ha z
    have hright := constantCoverFirstNormalizationPoint_stabilizer k κ Ω c j E G hfix a ha z'
    exact hleft.trans ((congrArg
      (fun S : Subgroup (ArithmeticFirstQuotient π.toMonoidHom.ker) => S.comap ι) hD).trans
        hright.symm)
  have hlifts : ∀ δ : Gal(κ/E), ∃ τ : Gal(Ω/W.left.functionField),
      τ ∈ MulAction.stabilizer Gal(Ω/W.left.functionField) (eN.hom z) ∧
        arithmeticFundamentalGroupHom E κ (jE ≫ cE) (W.left.genericExtensionMorphism Ω)
          (absoluteGenericGaloisToFundamentalGroup W.left Ω τ) = δ := by
    intro δ
    obtain ⟨τ, hτ, hlabel⟩ := exists_constantCoverDecomposition_arithmetic_lift
      k κ Ω c j E G hfix a ha z le_rfl δ
    refine ⟨τ, hτ, ?_⟩
    rw [constantBaseChangeOpen_structure]
    exact hlabel
  obtain ⟨τ, hτlabel, hτpoint⟩ := exists_geometric_displacement_of_full_arithmetic
    E κ Ω cE jE x hgE (eN.hom z) (eN.hom z') hzE hz'E
    (by rw [constantBaseChangeOpen_structure]; exact hDE) hlifts
  have hτone : πE (absoluteGenericGaloisToFundamentalGroup W.left Ω τ) = 1 :=
    (DFunLike.congr_fun hπE (absoluteGenericGaloisToFundamentalGroup W.left Ω τ)).symm.trans
      hτlabel
  let σ := τ.restrictScalars U.functionField
  have hquot : (φ (firstNormalizationGaloisMap (U := W.left) Ω πE τ) :
      ArithmeticFirstQuotient π.toMonoidHom.ker) = firstNormalizationGaloisMap Ω π σ :=
    constantCoverGenericFirstQuotientEquiv_genericGalois k κ Ω (j ≫ c) E G hfix a ha τ
  have hrestricted : restrictedArithmetic (arithmeticFirstProjection π) G
      (φ (firstNormalizationGaloisMap (U := W.left) Ω πE τ)) = 1 := by
    apply a.injective
    have hmark := constantCoverGenericFirstQuotientEquiv_arithmetic
      k κ Ω (j ≫ c) E G hfix a ha (firstNormalizationGaloisMap (U := W.left) Ω πE τ)
    exact hmark.trans (hτone.trans a.map_one.symm)
  have hσlabel : arithmeticFirstProjection π (firstNormalizationGaloisMap Ω π σ) = 1 := by
    rw [← hquot]
    exact congrArg (fun δ : G => (δ : Gal(κ/k))) hrestricted
  have hσpoint : σ • z = z' := by
    apply eN.hom.isOpenEmbedding.injective
    exact (constantCoverAbsoluteNormalizationIso_action k κ Ω c j E τ z).trans hτpoint
  apply (firstCoverGeometricNormalizationOrbit_eq_iff j Ω π
    (firstCoverNormalizationPointMk j Ω π z) (firstCoverNormalizationPointMk j Ω π z')).mpr
  refine ⟨⟨firstNormalizationGaloisMap Ω π σ, hσlabel⟩, ?_⟩
  exact (firstCoverNormalizationPointAction_mk j Ω π σ z).trans
    (congrArg (firstCoverNormalizationPointMk j Ω π) hσpoint)

end AnabelianGeometry.FiniteField

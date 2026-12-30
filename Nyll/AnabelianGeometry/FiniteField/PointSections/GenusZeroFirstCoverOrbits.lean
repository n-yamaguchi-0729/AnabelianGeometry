/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.GenusZeroConstantModel
public import Nyll.AnabelianGeometry.FiniteField.PointSections.RationalConfigurationNormalizationOrbits
public import Nyll.AnabelianGeometry.FiniteField.ConstantCovers.ConstantCoverNormalizationRationality
public import Nyll.AnabelianGeometry.FiniteField.ConstantCovers.ConstantCoverNormalizationDecomposition
public import Nyll.AnabelianGeometry.FiniteField.ConstantCovers.CanonicalConstantCoverQuotients
public import Nyll.EtaleFundamentalGroups.Inertia.NormalizationPointArithmeticImage
public import Nyll.GaloisCohomology.Topology.OpenConstantField
public import Nyll.GaloisCohomology.Kummer.Concrete.FixedSubgroupTopology
public import StacksFrontier.AlgebraicGeometry.Variety.GeometricIrreducibleComponents.ConnectedComponents

/-!
# Genus-zero geometric orbits of the original first cover

The original decomposition group's arithmetic image selects a finite
constant field. Enlarging it constructs a projective-line model and three
omitted rational points, and makes the two actual normalization points
rational on that same constant cover. The target model isomorphism preserves
the original source field and its entire absolute Galois action. Pair-function
separation therefore returns an actual geometric displacement, which descends
through the original constant-cover inclusion to the original first quotient.
-/

@[expose] public section

universe u

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open AlgebraicGeometry.SmoothProperCurve AlgebraicGeometry.ProjSpace TopologicalSpace
open EtaleFundamentalGroups EtaleFundamentalGroups.Inertia ProCGroups.Abelian
open scoped Pointwise

namespace AnabelianGeometry.FiniteField

open ArithmeticSection

attribute [local instance] genericCompositeQuasiCompact genericCompositeQuasiSeparated

/-- Equal decomposition stabilizers of arbitrary closed original first-cover
points have the same geometric orbit in genus zero with at least three actual
geometric boundary points. This includes original boundary points and the
small configurations `(0,3)` and `(0,4)`. The finite field, the rational model,
the rational centers and every normalization comparison are constructed. -/
theorem firstCoverGeometricNormalizationOrbit_eq_of_stabilizer_eq_of_genus_zero
    (k κ Ω : Type u) [Field k] [Finite k] [Field κ] [Field Ω]
    [Algebra k κ] [IsAlgClosed κ] [IsSepClosed κ] [IsSepClosure k κ]
    {X U : Scheme.{u}} [IsIntegral X] [IsNormalIntegral X]
    [IsIntegral U] [IsNormalIntegral U] [IsLocallyNoetherian U] [CompactSpace U]
    (c : X ⟶ Spec (.of k)) [IsProper c] [SmoothOfRelativeDimension 1 c]
    [GeometricallyIntegral c] (j : U ⟶ X) [IsOpenImmersion j]
    [GeometricallyConnected (j ≫ c)]
    [Algebra U.functionField Ω] [IsSepClosure U.functionField Ω] [IsSepClosed Ω]
    (hg : SmoothProperCurve.geometricGenus k c = 0)
    (hboundary : 2 < Nat.card (GeometricBoundaryPoint k κ c j))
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
  classical
  intro π
  have : GeometricallyConnected c :=
    AlgebraicGeometry.geometricallyConnected_of_geometricallyIrreducible c
  let Dz := MulAction.stabilizer (ArithmeticFirstQuotient π.toMonoidHom.ker)
    (firstCoverNormalizationPointMk j Ω π z)
  let G : OpenSubgroup Gal(κ/k) :=
    ⟨Dz.map (arithmeticFirstProjection π).toMonoidHom,
      firstCoverNormalizationPoint_arithmeticImage_isOpen k κ Ω c j z hz⟩
  obtain ⟨D, hDfix, hDcard⟩ :=
    KummerTheory.exists_finiteGaloisIntermediateField_fixing_le_of_open G
  obtain ⟨E, hDE, hmodel⟩ :=
    exists_genusZero_constantModel_above k κ c j hg hboundary D
  have : FiniteDimensional k E.toIntermediateField := E.finiteDimensional
  have : Finite E.toIntermediateField := Module.finite_of_finite k
  have : IsFiniteEtale (Spec.algebraMap k E) := constantField_specMap_isFiniteEtale k E
  obtain ⟨I, hI, s, hs, homit⟩ := hmodel
  have : IsSepClosure E κ :=
    ⟨inferInstance, Algebra.isSeparable_tower_top_of_isSeparable k E κ⟩
  let : Fintype E := Fintype.ofFinite E
  let ι : D →ₐ[k] E := IntermediateField.inclusion
    ((FiniteGaloisIntermediateField.le_iff D E).mp hDE)
  have huinj : Function.Injective (Units.map ι.toMonoidHom) := by
    intro u v h
    apply Units.ext
    exact ι.injective (congrArg (fun a : Eˣ => (a : E)) h)
  have hcard : 1 < Nat.card Eˣ :=
    hDcard.trans_le (Nat.card_le_card_of_injective (Units.map ι.toMonoidHom) huinj)
  let GE : OpenSubgroup Gal(κ/k) :=
    ⟨E.fixingSubgroup, E.toIntermediateField.fixingSubgroup_isOpen⟩
  have hfix : E.toIntermediateField.fixingSubgroup = GE.toSubgroup := rfl
  let a : GE ≃ₜ* Gal(κ/E) := KummerTheory.fixingSubgroupContinuousEquiv E.toIntermediateField
  have ha : ∀ (σ : GE) (t : κ), a σ t = (σ : Gal(κ/k)) t := fun _ _ => rfl
  have hGE : GE.toSubgroup ≤ G.toSubgroup := by
    intro σ hσ
    apply hDfix
    apply (IntermediateField.mem_fixingSubgroup_iff D.toIntermediateField σ).mpr
    intro t ht
    exact (IntermediateField.mem_fixingSubgroup_iff E.toIntermediateField σ).mp hσ t
      (((FiniteGaloisIntermediateField.le_iff D E).mp hDE) ht)
  let W : FiniteEtale U :=
    (FiniteEtale.pullback (j ≫ c)).obj (originalConstantFieldCover k E)
  have : CompactSpace ((Functor.fromPUnit U).obj W.right) :=
    inferInstanceAs (CompactSpace U)
  have : CompactSpace W.left := QuasiCompact.compactSpace_of_compactSpace W.hom
  let cE := constantBaseChangeCompactificationStructure k E c
  let jE : W.left ⟶ constantBaseChangeCompactification k E c :=
    constantBaseChangeOpen k E c j
  let fE : W.left ⟶ Spec (.of E) :=
    Limits.pullback.fst (originalConstantFieldCover k E).hom (j ≫ c)
  let jP : W.left ⟶ (projectiveLineRatFuncModel E).C := jE ≫ I.hom
  have hbaseP : jP ≫ (projectiveLineRatFuncModel E).toBase = fE := by
    rw [Category.assoc, hI, constantBaseChangeOpen_structure]
  let : Algebra U.functionField W.left.functionField := finiteEtaleFunctionFieldAlgebra W
  let instLΩ : Algebra W.left.functionField Ω :=
    constantCoverGenericFieldAlgebra k κ Ω (j ≫ c) E.toIntermediateField
  have : IsScalarTower U.functionField W.left.functionField Ω :=
    constantCover_genericField_isScalarTower k κ Ω (j ≫ c) E.toIntermediateField
  have : IsSepClosure W.left.functionField Ω :=
    constantCover_isSepClosure k κ Ω (j ≫ c) E.toIntermediateField
  let πE : π₁ᵉᵗ(W.left.genericExtensionMorphism Ω) →ₜ* Gal(κ/E) :=
    arithmeticFundamentalGroupHom E κ fE (W.left.genericExtensionMorphism Ω)
  let eN := constantCoverAbsoluteNormalizationIso k κ Ω c j E.toIntermediateField
  let _ := openGenericNormalizationPointAction j Ω
  let _ := openGenericNormalizationPointAction jE Ω
  let _ := openGenericNormalizationPointAction jP Ω
  obtain ⟨x, y, hx, hy⟩ := exists_constantCover_rationalPoints_of_stabilizer_eq
    k κ Ω c j E.toIntermediateField GE hfix a ha z z' hz hz' hD hGE
  have hxP : (x.val ≫ I.hom) ≫ (projectiveLineRatFuncModel E).toBase = 𝟙 _ := by
    rw [Category.assoc, hI]
    exact x.property
  have hyP : (y.val ≫ I.hom) ≫ (projectiveLineRatFuncModel E).toBase = 𝟙 _ := by
    rw [Category.assoc, hI]
    exact y.property
  obtain ⟨xp, hxp⟩ := exists_projectiveRationalPoint_of_section E (x.val ≫ I.hom) hxP
  obtain ⟨yp, hyp⟩ := exists_projectiveRationalPoint_of_section E (y.val ≫ I.hom) hyP
  let pE := W.left.genericExtensionMorphism Ω ≫ jE
  let pP := W.left.genericExtensionMorphism Ω ≫ jP
  have hfactorP : pP ≫ I.inv = pE := by
    change (W.left.genericExtensionMorphism Ω ≫ (jE ≫ I.hom)) ≫ I.inv = _
    rw [Category.assoc, Category.assoc, I.hom_inv_id, Category.comp_id]
  let eP := finiteTargetNormalizationIso pE pP I.inv hfactorP
  have hePbase : eP.hom ≫ pP.fromNormalization = pE.fromNormalization ≫ I.hom := by
    apply (cancel_mono I.inv).mp
    rw [Category.assoc, Category.assoc, I.hom_inv_id, Category.comp_id]
    exact finiteTargetNormalizationIso_hom_fromNormalization pE pP I.inv hfactorP
  have hePaction (τ : Gal(Ω/W.left.functionField)) (t : pE.normalization) :
      eP.hom (τ • t) = τ • eP.hom t := by
    change eP.hom (openGenericNormalizationEndomorphism jE Ω τ⁻¹ t) =
      openGenericNormalizationEndomorphism jP Ω τ⁻¹ (eP.hom t)
    exact congrArg (fun m => m t)
      (finiteTargetNormalizationIso_hom_sourceMap pE pP I.inv hfactorP
        (Spec.map (CommRingCat.ofHom (τ⁻¹).toRingHom))
        ((Category.assoc _ _ _).symm.trans
          (congrArg (fun m => m ≫ jP)
            (genericExtensionMorphism_specMap_algEquiv W.left Ω τ⁻¹))))
  let _ : MulAction (ArithmeticFirstQuotient πE.toMonoidHom.ker)
      (FirstCoverNormalizationPoint (U := W.left) jE Ω πE) :=
    firstCoverNormalizationPointAction (U := W.left) jE Ω πE
  let _ : MulAction (ArithmeticFirstQuotient πE.toMonoidHom.ker)
      (FirstCoverNormalizationPoint (U := W.left) jP Ω πE) :=
    firstCoverNormalizationPointAction (U := W.left) jP Ω πE
  have hePstab (t : pE.normalization) :
      MulAction.stabilizer (ArithmeticFirstQuotient πE.toMonoidHom.ker)
          (firstCoverNormalizationPointMk (U := W.left) jP Ω πE (eP.hom t)) =
        MulAction.stabilizer (ArithmeticFirstQuotient πE.toMonoidHom.ker)
          (firstCoverNormalizationPointMk (U := W.left) jE Ω πE t) := by
    rw [firstCoverNormalizationPoint_stabilizer, firstCoverNormalizationPoint_stabilizer]
    apply congrArg (fun H : Subgroup Gal(Ω/W.left.functionField) =>
      H.map (firstNormalizationGaloisMap Ω πE))
    ext τ
    change τ • eP.hom t = eP.hom t ↔ τ • t = t
    rw [← hePaction]
    exact eP.hom.isOpenEmbedding.injective.eq_iff
  have hDP : MulAction.stabilizer (ArithmeticFirstQuotient πE.toMonoidHom.ker)
        (firstCoverNormalizationPointMk (U := W.left) jP Ω πE (eP.hom (eN.hom z))) =
      MulAction.stabilizer (ArithmeticFirstQuotient πE.toMonoidHom.ker)
        (firstCoverNormalizationPointMk (U := W.left) jP Ω πE (eP.hom (eN.hom z'))) := by
    rw [hePstab, hePstab]
    let φ := constantCoverGenericFirstQuotientEquiv
      k κ Ω (j ≫ c) E.toIntermediateField GE hfix a ha
    let ι := ((arithmeticPreimage (arithmeticFirstProjection π) GE).toSubgroup.subtype).comp
      φ.toMonoidHom
    have hleft : MulAction.stabilizer (ArithmeticFirstQuotient πE.toMonoidHom.ker)
        (firstCoverNormalizationPointMk (U := W.left) jE Ω πE (eN.hom z)) =
        (MulAction.stabilizer (ArithmeticFirstQuotient π.toMonoidHom.ker)
          (firstCoverNormalizationPointMk j Ω π z)).comap ι :=
      constantCoverFirstNormalizationPoint_stabilizer
        k κ Ω c j E.toIntermediateField GE hfix a ha z
    have hright : MulAction.stabilizer (ArithmeticFirstQuotient πE.toMonoidHom.ker)
        (firstCoverNormalizationPointMk (U := W.left) jE Ω πE (eN.hom z')) =
        (MulAction.stabilizer (ArithmeticFirstQuotient π.toMonoidHom.ker)
          (firstCoverNormalizationPointMk j Ω π z')).comap ι :=
      constantCoverFirstNormalizationPoint_stabilizer
        k κ Ω c j E.toIntermediateField GE hfix a ha z'
    exact hleft.trans
      ((congrArg (fun H : Subgroup (ArithmeticFirstQuotient π.toMonoidHom.ker) =>
        H.comap ι) hD).trans hright.symm)
  have hzP : pP.fromNormalization (eP.hom (eN.hom z)) = projectiveRationalPoint xp :=
    (congrArg (fun m => m (eN.hom z)) hePbase).trans
      ((congrArg I.hom hx.symm).trans hxp)
  have hz'P : pP.fromNormalization (eP.hom (eN.hom z')) = projectiveRationalPoint yp :=
    (congrArg (fun m => m (eN.hom z')) hePbase).trans
      ((congrArg I.hom hy.symm).trans hyp)
  obtain ⟨τ, hτlabel, hτpoint⟩ :=
    rationalConfiguration_exists_geometric_normalization_displacement
      E κ Ω jP s hs homit hcard xp yp (eP.hom (eN.hom z)) (eP.hom (eN.hom z'))
      hzP hz'P (by rw [hbaseP]; exact hDP)
  have hτone : πE (absoluteGenericGaloisToFundamentalGroup W.left Ω τ) = 1 := by
    simpa only [hbaseP] using hτlabel
  have hτE : τ • eN.hom z = eN.hom z' := by
    apply eP.hom.isOpenEmbedding.injective
    exact (hePaction τ (eN.hom z)).trans hτpoint
  let φ := constantCoverGenericFirstQuotientEquiv
    k κ Ω (j ≫ c) E.toIntermediateField GE hfix a ha
  let σ := τ.restrictScalars U.functionField
  have hquot : (φ (firstNormalizationGaloisMap Ω πE τ) :
      ArithmeticFirstQuotient π.toMonoidHom.ker) = firstNormalizationGaloisMap Ω π σ :=
    constantCoverGenericFirstQuotientEquiv_genericGalois
      k κ Ω (j ≫ c) E.toIntermediateField GE hfix a ha τ
  have hrestricted : restrictedArithmetic (arithmeticFirstProjection π) GE
      (φ (firstNormalizationGaloisMap Ω πE τ)) = 1 := by
    apply a.injective
    have hmark := constantCoverGenericFirstQuotientEquiv_arithmetic
      k κ Ω (j ≫ c) E.toIntermediateField GE hfix a ha (firstNormalizationGaloisMap Ω πE τ)
    exact hmark.trans (hτone.trans a.map_one.symm)
  have hσlabel : arithmeticFirstProjection π (firstNormalizationGaloisMap Ω π σ) = 1 := by
    rw [← hquot]
    exact congrArg (fun δ : GE => (δ : Gal(κ/k))) hrestricted
  have hσpoint : σ • z = z' := by
    apply eN.hom.isOpenEmbedding.injective
    exact (constantCoverAbsoluteNormalizationIso_action
      k κ Ω c j E.toIntermediateField τ z).trans hτE
  apply (firstCoverGeometricNormalizationOrbit_eq_iff j Ω π _ _).mpr
  refine ⟨⟨firstNormalizationGaloisMap Ω π σ, hσlabel⟩, ?_⟩
  exact (firstCoverNormalizationPointAction_mk j Ω π σ z).trans
    (congrArg (firstCoverNormalizationPointMk j Ω π) hσpoint)

end AnabelianGeometry.FiniteField

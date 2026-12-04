/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.GrothendieckConjecture.MStep.NumberField.MixedQuotient.PuncturedCurves.OriginalCurveIsomorphismUniqueness
public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.AbelianActions.SelectedMarkingAbelianCoefficientAction
public import Nyll.AnabelianGeometry.WeightFiltration.BoundaryInertia.TameOriginalBoundaryChart
public import Nyll.AlgebraicCurves.Models.Construction.LiteralArithmeticCurveModel
public import Nyll.EtaleFundamentalGroups.FiniteEtale.FiniteField.CoefficientPullback
public import Nyll.EtaleFundamentalGroups.FiniteEtale.FiniteField.ModelOverlap
public import Nyll.AlgebraicCurves.Geometry.IsClosedSingletonNeGenericPoint

/-! # Effective descent from the full abelian action on the literal geometric opens -/

public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.FiniteEtale AlgebraicGeometry.SmoothProperCurve
open AlgebraicCurve CategoryTheory CategoryTheory.Limits EtaleFundamentalGroups
open SchemeTheory EtaleFundamentalGroups.Inertia ProCGroups.Abelian TopologicalSpace
open EtaleFundamentalGroups.Tame ProCGroups.Abelian.MixedAbelianProSigma
open AnabelianGeometry.GeometricFundamentalGroup

namespace AnabelianGeometry.ArithmeticIsomorphisms

/-- A specified finite-model lift with the full abelian action of the
original mixed arithmetic equivalence descends to the original open curves.
Both actions use the literal geometric points of the selected arithmetic markings. -/
theorem exists_originalIso_of_literalGeometricAbelianComparison
    (k L K : Type) [Field k] [Field L] [Field K]
    [Algebra k L] [Algebra L K] [Algebra k K] [IsScalarTower k L K]
    [FiniteDimensional k L] [_root_.IsGalois k L] [IsSepClosure k K] [Normal k K]
    [CharZero K] [IsAlgClosed K]
    {C D X Y : Scheme} [IsIntegral X] [IsIntegral Y] [CompactSpace X] [CompactSpace Y]
    [QuasiSeparatedSpace X] [QuasiSeparatedSpace Y]
    (c : C ⟶ Spec (.of k)) (d : D ⟶ Spec (.of k)) [IsProper c] [IsProper d]
    [SmoothOfRelativeDimension 1 c] [SmoothOfRelativeDimension 1 d]
    [GeometricallyIntegral c] [GeometricallyIntegral d]
    (j : X ⟶ C) [IsOpenImmersion j] (i : Y ⟶ D) [IsOpenImmersion i] :
    let f := j ≫ c
    let g := i ≫ d
    let b := Spec.algebraMap k K
    let U := (pullback b f : Scheme)
    let V := (pullback b g : Scheme)
    let _ : IsIntegral U := EtaleFundamentalGroups.Tame.originalGeometricOpen_isIntegral k K c j
    let _ : IsIntegral V := EtaleFundamentalGroups.Tame.originalGeometricOpen_isIntegral k K d i
    let Ω₁ := SeparableClosure X.functionField
    let Ω₂ := SeparableClosure Y.functionField
    let m₁ := tameGenericMarking k K f
    let m₂ := tameGenericMarking k K g
    let _ : Algebra U.functionField Ω₁ := m₁.fieldAlgebra
    let _ : Algebra V.functionField Ω₂ := m₂.fieldAlgebra
    let x := U.genericExtensionMorphism Ω₁
    let y := V.genericExtensionMorphism Ω₂
    let p := arithmeticFundamentalGroupHom k K f (x ≫ pullback.snd b f)
    let q := arithmeticFundamentalGroupHom k K g (y ≫ pullback.snd b g)
    (3 ≤ Nat.card ((Set.range (coefficientModelMap b c j))ᶜ : Set ↥(pullback b c : Scheme))) →
    ∀ (sigma : Set ℕ) (E : ArithmeticQuotient sigma p.ker ≃ₜ* ArithmeticQuotient sigma q.ker)
      (hE : ∀ z, arithmeticProjection sigma q (E z) = arithmeticProjection sigma p z)
      (I : pullback (Spec.algebraMap k L) f ≅ pullback (Spec.algebraMap k L) g)
      (hI : I.hom ≫ pullback.fst (Spec.algebraMap k L) g = pullback.fst (Spec.algebraMap k L) f)
      (t : fiber (x ≫ (constantCoverIsoScalarExtension k L K f g I hI).hom) ≅ fiber y),
      (∀ v, geometricAbelianMap x y (constantCoverIsoScalarExtension k L K f g I hI).hom t v =
        geometricAbelianEquivOfMixed k K f g x y sigma E hE v) →
      ∃ (J : X ≅ Y) (hJ : J.hom ≫ g = f),
        coefficientBaseChangeSchemeIso b f g J hJ =
          constantCoverIsoScalarExtension k L K f g I hI := by
  intro f g b U V hU hV Ω₁ Ω₂ m₁ m₂ hAlg₁ hAlg₂ x y p q hCard sigma E hE I hI t hCompare
  let : IsSepClosure U.functionField Ω₁ := m₁.geometricClosure
  let : Surjective f := ⟨fun u ↦ ⟨Nonempty.some inferInstance, Subsingleton.elim _ u⟩⟩
  let : GeometricallyIntegral f := GeometricallyIntegral.comp_of_isOpenImmersion j c
  let : GeometricallyConnected f := by
    constructor
    intro κ _ a Z v w he
    let : IsIntegral Z := GeometricallyIntegral.geometrically_isIntegral (f := f) a v w he
    infer_instance
  let : QuasiCompact f := quasiCompact_of_compactSpace f
  let : CompactSpace U := inferInstanceAs (CompactSpace (pullback b f : Scheme))
  have hX (σ : Gal(K/k)) (s : fiber (x ≫ (coefficientBaseChangeIso k K f σ).hom) ≅ fiber x) z :
      geometricAbelianMap x x (coefficientBaseChangeIso k K f σ).hom s z =
        geometricAbelianGaloisAction k K X f x σ⁻¹ z :=
    geometricAbelianMap_of_tameGenericMarking k K f m₁ σ s z
  have hY (σ : Gal(K/k)) (s : fiber (y ≫ (coefficientBaseChangeIso k K g σ).hom) ≅ fiber y) z :
      geometricAbelianMap y y (coefficientBaseChangeIso k K g σ).hom s z =
        geometricAbelianGaloisAction k K Y g y σ⁻¹ z :=
    geometricAbelianMap_of_tameGenericMarking k K g m₂ σ s z
  let Cbar := pullback b c
  let cbar := pullback.fst b c
  let jbar := coefficientModelMap b c j
  let : IsIntegral Cbar :=
    GeometricallyIntegral.geometrically_isIntegral (f := c) b (pullback.snd b c) cbar
      (IsPullback.of_hasPullback b c).flip
  let : IsProper cbar := MorphismProperty.of_isPullback (P := @IsProper)
    (IsPullback.of_hasPullback b c).flip inferInstance
  let : SmoothOfRelativeDimension 1 cbar :=
    MorphismProperty.of_isPullback (P := @SmoothOfRelativeDimension 1)
      (IsPullback.of_hasPullback b c).flip inferInstance
  let hOpen : IsOpenImmersion jbar :=
    MorphismProperty.of_isPullback (P := @IsOpenImmersion)
      (coefficientBaseChange_isPullback b c j).flip inferInstance
  let : Algebra K Cbar.functionField := (baseToFunctionField cbar).toAlgebra
  let M : CurveModel K Cbar.functionField := literalCurveModel cbar
  let : IsCurveOver K Cbar.functionField := (literalCurveModel_functionField_properties cbar).1
  have hj : DenseRange jbar :=
    jbar.isOpenEmbedding.isOpenMap.denseRange_of_isPreirreducibleSpace jbar
  have hb : jbar ≫ M.toBase = pullback.fst b f := pullback.lift_fst _ _ _
  let e := jbar.functionFieldRingEquivOfIsOpenImmersion
  let : Algebra Cbar.functionField U.functionField := e.toRingHom.toAlgebra
  have heField : algebraMap Cbar.functionField U.functionField =
      (jbar.functionFieldMap hj).comp M.ffEquiv.toRingHom := rfl
  let : Algebra Cbar.functionField Ω₁ :=
    ((algebraMap U.functionField Ω₁).comp e.toRingHom).toAlgebra
  let : IsScalarTower Cbar.functionField U.functionField Ω₁ :=
    IsScalarTower.of_algebraMap_eq' rfl
  have heΩ₁ : (algebraMap Cbar.functionField Ω₁).comp e.symm.toRingHom =
      (RingEquiv.refl Ω₁).toRingHom.comp (algebraMap U.functionField Ω₁) := by
    apply RingHom.ext
    intro a
    change algebraMap U.functionField Ω₁ (e (e.symm a)) = algebraMap U.functionField Ω₁ a
    rw [e.apply_symm_apply]
  let : Algebra.IsSeparable Cbar.functionField Ω₁ :=
    Algebra.IsSeparable.of_equiv_equiv e.symm (RingEquiv.refl Ω₁) heΩ₁
  let : IsSepClosure Cbar.functionField Ω₁ := ⟨inferInstance, inferInstance⟩
  let : Algebra K Ω₁ :=
    ((algebraMap Cbar.functionField Ω₁).comp (algebraMap K Cbar.functionField)).toAlgebra
  let : IsScalarTower K Cbar.functionField Ω₁ := IsScalarTower.of_algebraMap_eq' rfl
  let (v : M.openBoundaryPlaces jbar) : Algebra v.val.toValuationSubring Ω₁ :=
    Algebra.ofSubsemiring v.val.toValuationSubring
  let (v : M.openBoundaryPlaces jbar) :
      IsScalarTower v.val.toValuationSubring Cbar.functionField Ω₁ :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let (v : M.openBoundaryPlaces jbar) : IsScalarTower K v.val.toValuationSubring Ω₁ := by
    apply IsScalarTower.of_algebraMap_eq
    intro a
    change algebraMap K Ω₁ a =
      algebraMap Cbar.functionField Ω₁ (algebraMap K Cbar.functionField a)
    exact IsScalarTower.algebraMap_apply K Cbar.functionField Ω₁ a
  choose Q hQ using fun v : M.openBoundaryPlaces jbar => by
    let : Nontrivial (normalizationCommAlgCat v.val.toValuationSubring Ω₁) :=
      (inferInstance : Nontrivial (integralClosure v.val.toValuationSubring Ω₁))
    exact Ideal.exists_maximal (normalizationCommAlgCat v.val.toValuationSubring Ω₁)
  let (v : M.openBoundaryPlaces jbar) : (Q v).IsMaximal := hQ v
  let B := (Set.range jbar)ᶜ
  have hgen : genericPoint Cbar ∈ Set.range jbar :=
    ((genericPoint_spec Cbar).mem_open_set_iff jbar.isOpenEmbedding.isOpen_range).mpr
      ⟨jbar (genericPoint U), Set.mem_univ _, Set.mem_range_self _⟩
  let toClosed (z : B) : {z : closedPoints M.C // z.val ∉ Set.range jbar} :=
    ⟨⟨z.val, isClosed_singleton_of_ne_genericPoint cbar z.val
      (fun h => z.property (h.symm ▸ hgen))⟩, z.property⟩
  let eB : B ≃ {z : closedPoints M.C // z.val ∉ Set.range jbar} :=
    { toFun := toClosed
      invFun := fun z => ⟨z.val.val, z.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let r := M.placeEquiv.symm.subtypeEquivOfSubtype
    (p := fun z : closedPoints M.C => z.val ∉ Set.range jbar)
  have hthree : 3 ≤ Nat.card (M.openBoundaryPlaces jbar) :=
    (Nat.card_congr (r.trans eB.symm)).symm ▸ hCard
  let hOpenModel : IsOpenImmersion
      (show (pullback (Spec.algebraMap k K) f : Scheme) ⟶ M.C from jbar) := hOpen
  have h := exists_originalIso_of_geometricAbelianComparison k L K f g M jbar hj hb heField
    Q hthree y I hI t hX hY sigma
  exact h E hE hCompare

end AnabelianGeometry.ArithmeticIsomorphisms

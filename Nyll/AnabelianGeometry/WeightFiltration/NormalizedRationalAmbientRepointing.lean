module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AnabelianGeometry.GrothendieckConjecture.Full.GenusZero.PuncturedCurves.RationalConfigurationWeakIsom
public import Nyll.ProCGroups.Topologies.ArithmeticInnerCorrectionFiberTransport
public import Nyll.EtaleFundamentalGroups.Inertia.AbsoluteGenericGaloisPointedSquare
public import Nyll.AnabelianGeometry.WeightFiltration.BoundaryInertia.BoundaryPrimeParameterPointwise
public import Nyll.AnabelianGeometry.WeightFiltration.MarkedModels.LinearModelInertiaParameter
public import Nyll.AnabelianGeometry.WeightFiltration.BoundaryInertia.MetabelianBoundaryPrimaryConjugacy
public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.MetabelianQuotients.MetabelianOuterSchemeIsomorphism
public import Nyll.AnabelianGeometry.WeightFiltration.NormalizedAmbientArithmeticRelabelling
public import Nyll.AnabelianGeometry.WeightFiltration.MarkedModels.OriginalModelClosedCuspDecomposition
public import Nyll.AnabelianGeometry.WeightFiltration.BoundaryInertia.SplitCuspidalParameterCyclotomic
public import Nyll.AnabelianGeometry.WeightFiltration.BoundaryInertia.SplitMarkedPrimaryFromBoundary
public import Nyll.AnabelianGeometry.WeightFiltration.SplitMetabelianParameterRepresentative

/-! # Corrected ambient repointing of the actual normalized rational model -/

public section

noncomputable section

open CategoryTheory CategoryTheory.PreGaloisCategory AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open AlgebraicGeometry.ProjSpace AlgebraicCurve SchemeTheory EtaleFundamentalGroups.Inertia
open ProCGroups ProCGroups.ProC ProCGroups.Abelian ProCGroups.FiniteStepSolvableQuotients
open AnabelianGeometry.ArithmeticIsomorphisms AnabelianGeometry.GeometricFundamentalGroup
open AnabelianGeometry.CuspidalInertia

namespace AnabelianGeometry.WeightFiltration

universe u v

attribute [local instance] MvPolynomial.gradedAlgebra
  rationalConfigurationGeometricFieldAlgebra rationalConfigurationGeometricConstantAlgebra
  rationalConfigurationGeometricField_scalarTower
  placeBaseAmbientAlgebra placeBaseAmbientTower placeConstantAmbientTower
  proCResidualCore_isClosed residualQuotient_totallyDisconnectedSpace compactMarkedCuspKernel

private theorem sourcePath_of_identity
    {V : Scheme} [ConnectedSpace V]
    {Ω Λ : Type} [Field Ω] [Field Λ] [IsSepClosed Ω] [IsSepClosed Λ]
    (x : Spec (.of Ω) ⟶ V) (y : Spec (.of Λ) ⟶ V)
    (E : Spec (.of Ω) ≅ Spec (.of Λ)) (h : E.hom ≫ y = x ≫ 𝟙 V)
    (z : Aut (fiber x)) :
    let S := fiberSourceIso y E ≪≫ eqToIso (congrArg fiber (h.trans (Category.comp_id x)))
    let T := eqToIso (congrArg fiber h.symm) ≪≫ (fiberSourceIso y E).symm
    T.conjAut (fundamentalGroupHom (𝟙 V) x z) = S.symm.conjAut z := by
  intro S T
  let A := eqToIso (congrArg fiber (Category.comp_id x))
  have hA : A.conjAut (fundamentalGroupHom (𝟙 V) x z) = z := by
    have hz := pointedGroupMap_eq_conj_of_equal_point (𝟙 V) x x (Category.comp_id x) z
    rw [pointedFundamentalGroupHom_id] at hz
    exact hz.symm
  have hT : A ≪≫ S.symm = T := by
    change A ≪≫ (fiberSourceIso y E ≪≫
      eqToIso (congrArg fiber (h.trans (Category.comp_id x)))).symm = _
    rw [Iso.trans_symm, ← Iso.trans_assoc]
    change (eqToIso (congrArg fiber (Category.comp_id x)) ≪≫
      eqToIso (congrArg fiber (h.trans (Category.comp_id x)).symm)) ≪≫ _ = _
    rw [eqToIso_trans]
  rw [← hT, Iso.trans_conjAut, hA]

private theorem exists_identityChart_geometric_repointing
    {K F Ω Λ : Type} [Field K] [CharZero K] [IsAlgClosed K] [Field F] [Algebra K F]
    [Field Ω] [Field Λ] (M : CurveModel K F) {V : Scheme} [IsIntegral V] [CompactSpace V]
    (j : V ⟶ M.C) [IsOpenImmersion j] (hj : DenseRange j) :
    let coord := (j.functionFieldMap hj).comp M.ffEquiv.toRingHom
    let : Algebra F V.functionField := coord.toAlgebra
    ∀ [Algebra V.functionField Ω] [Algebra V.functionField Λ],
    let : Algebra F Ω := ((algebraMap V.functionField Ω).comp coord).toAlgebra
    let : Algebra F Λ := ((algebraMap V.functionField Λ).comp coord).toAlgebra
    let : IsScalarTower F V.functionField Ω := IsScalarTower.of_algebraMap_eq' rfl
    let : IsScalarTower F V.functionField Λ := IsScalarTower.of_algebraMap_eq' rfl
    ∀ [Algebra K Ω] [Algebra K Λ] [IsScalarTower K F Ω] [IsScalarTower K F Λ]
    [IsSepClosed Ω] [IsSepClosed Λ]
    [Module.IsTorsionFree V.functionField Ω] [Module.IsTorsionFree V.functionField Λ]
    [IsAlgClosure V.functionField Ω] [IsAlgClosure V.functionField Λ]
    [IsSepClosure V.functionField Ω] [IsSepClosure V.functionField Λ]
    [IsSepClosure F Ω] [IsSepClosure F Λ]
    [∀ v : M.openBoundaryPlaces j, Algebra v.val.toValuationSubring Ω]
    [∀ v : M.openBoundaryPlaces j, IsScalarTower v.val.toValuationSubring F Ω]
    [∀ v : M.openBoundaryPlaces j, IsScalarTower K v.val.toValuationSubring Ω]
    [∀ v : M.openBoundaryPlaces j, Algebra v.val.toValuationSubring Λ]
    [∀ v : M.openBoundaryPlaces j, IsScalarTower v.val.toValuationSubring F Λ]
    [∀ v : M.openBoundaryPlaces j, IsScalarTower K v.val.toValuationSubring Λ]
    (Q : ∀ v : M.openBoundaryPlaces j, Ideal (normalizationCommAlgCat v.val.toValuationSubring Ω))
    (R : ∀ v : M.openBoundaryPlaces j, Ideal (normalizationCommAlgCat v.val.toValuationSubring Λ))
    [∀ v, (Q v).IsMaximal] [∀ v, (R v).IsMaximal],
    let hf := RingHom.algebraMap_toAlgebra coord
    let x := V.genericExtensionMorphism Ω
    let y := V.genericExtensionMorphism Λ
    ∃ (a : Λ ≃ₐ[K] Ω)
      (hpt : Spec.map (CommRingCat.ofHom a.toRingEquiv.toRingHom) ≫ y = x),
      let E := Scheme.Spec.mapIso a.toRingEquiv.toCommRingCatIso.op
      let S := fiberSourceIso y E ≪≫ eqToIso (congrArg fiber hpt)
      ∀ (v : M.openBoundaryPlaces j) (w : (primeToRootsSystem K K).inverseLimit),
        TopologicalAbelianization.mk _ (S.symm.conjAut (boundaryPlaceInertiaLift M j hj hf Q v w)) =
          boundaryPlaceInertiaHom M j hj hf R v w := by
  intro coord fieldAlgebra algVΩ algVΛ algFΩ algFΛ towerFΩ towerFΛ
    algKΩ algKΛ towerKΩ towerKΛ closedΩ closedΛ torsionΩ torsionΛ
    algClosureΩ algClosureΛ sepVΩ sepVΛ sepFΩ sepFΛ
    valΩ valTowerΩ constTowerΩ valΛ valTowerΛ constTowerΛ Q R maxQ maxR hf x y
  let hI : (Iso.refl V).hom ≫ j = j ≫ (Iso.refl M.C).hom :=
    (Category.id_comp j).trans (Category.comp_id j).symm
  obtain ⟨a, hpt, hInertia⟩ := exists_modelIso_boundaryInertiaLift_transport (Λ := Λ)
    M M j j hj hj hf hf Q (Iso.refl M.C) (Category.id_comp _) (Iso.refl V) hI
  refine ⟨a, hpt.trans (Category.comp_id x), ?_⟩
  intro E S v w
  have hPlace : boundaryPlaceEquivOfModelIso M M j j (Iso.refl M.C) (Iso.refl V) hI v = v := by
    apply Subtype.ext
    apply M.placeEquiv.symm.injective
    apply Subtype.ext
    exact boundaryPlaceEquivOfModelIso_center M M j j (Iso.refl M.C) (Iso.refl V) hI v
  have hh := hInertia v
  dsimp only at hh
  rw [hPlace] at hh
  obtain ⟨P, hP, hParam⟩ := hh
  let : P.IsMaximal := hP
  have hsurj : Function.Surjective (algebraMap F V.functionField) := by
    rw [hf]
    exact j.functionFieldRingEquivOfIsOpenImmersion.surjective.comp M.ffEquiv.surjective
  have hPath := sourcePath_of_identity x y E hpt (boundaryPlaceInertiaLift M j hj hf Q v w)
  have ht := hPath.symm.trans (hParam w)
  have hpr := boundaryPlaceInertiaHom_apply_of_maximal M j hj hf R v P hsurj w
  exact (congrArg (TopologicalAbelianization.mk _) ht).trans hpr.symm

private theorem kernelAbelian_eq_of_metabelianPrimary_eq
    {G K : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
    (E : MaxSolvQuot G 2 ≃ₜ* K) (a b : MaxSolvQuot G 2)
    (h : metabelianAbelianProjection G a = metabelianAbelianProjection G b) :
    TopologicalAbelianization.mk K (E a) = TopologicalAbelianization.mk K (E b) := by
  have h' := (metabelianAbelianizationEquiv_projection G a).symm.trans
    ((congrArg (metabelianAbelianizationEquiv G) h).trans
      (metabelianAbelianizationEquiv_projection G b))
  exact (TopologicalAbelianization.congr_apply_mk E a).symm.trans
    ((congrArg (TopologicalAbelianization.congr E) h').trans
      (TopologicalAbelianization.congr_apply_mk E b))

private theorem arithmeticFundamentalGroupHom_reverse_source_path_label
    (k κ Ω Λ : Type) [Field k] [Field κ] [Field Ω] [Field Λ]
    [Algebra k κ] [IsSepClosure k κ] [IsSepClosed κ] [IsSepClosed Ω] [IsSepClosed Λ]
    [Algebra k Ω] [Algebra k Λ] [Algebra κ Ω] [Algebra κ Λ]
    [IsScalarTower k κ Ω] [IsScalarTower k κ Λ]
    {X : Scheme} (f : X ⟶ Spec (.of k)) (x : Spec (.of Ω) ⟶ X) (y : Spec (.of Λ) ⟶ X)
    (a : Λ ≃ₐ[κ] Ω) (h : Spec.map (CommRingCat.ofHom a.toRingEquiv.toRingHom) ≫ y = x)
    (hx : x ≫ f = ξ k Ω) (hy : y ≫ f = ξ k Λ) (z : Aut (fiber x)) :
    let E := Scheme.Spec.mapIso a.toRingEquiv.toCommRingCatIso.op
    let T := fiberSourceIso y E ≪≫ eqToIso (congrArg fiber h)
    let δ := sharedKummerArithmeticLabel k κ Λ * (sharedKummerArithmeticLabel k κ Ω)⁻¹
    arithmeticFundamentalGroupHom k κ f y (T.symm.conjAut z) =
      δ * arithmeticFundamentalGroupHom k κ f x z * δ⁻¹ := by
  intro E T δ
  let qX := arithmeticFundamentalGroupHom k κ f x
  let qY := arithmeticFundamentalGroupHom k κ f y
  have hz : T.conjAut (T.symm.conjAut z) = z := T.conjAut.apply_symm_apply z
  have h' := arithmeticFundamentalGroupHom_linear_source_path_label
    k κ Λ Ω f y x a h hy hx (T.symm.conjAut z)
  change qX (T.conjAut (T.symm.conjAut z)) =
    (sharedKummerArithmeticLabel k κ Ω * (sharedKummerArithmeticLabel k κ Λ)⁻¹) *
      qY (T.symm.conjAut z) *
      (sharedKummerArithmeticLabel k κ Ω * (sharedKummerArithmeticLabel k κ Λ)⁻¹)⁻¹ at h'
  have hd : sharedKummerArithmeticLabel k κ Ω * (sharedKummerArithmeticLabel k κ Λ)⁻¹ =
      δ⁻¹ := by dsimp only [δ]; group
  rw [hz, hd, inv_inv] at h'
  calc
    qY (T.symm.conjAut z) = δ * (δ⁻¹ * qY (T.symm.conjAut z) * δ) * δ⁻¹ := by group
    _ = δ * qX z * δ⁻¹ := congrArg (fun b => δ * b * δ⁻¹) h'.symm

private theorem rationalConfiguration_arithmetic_base_eq
    (k κ : Type) [Field k] [CharZero k] [Field κ] [CharZero κ] [IsAlgClosed κ] [Algebra k κ]
    [Algebra.IsAlgebraic k κ]
    (s : Finset (Projectivization k (k × k))) (Ω : Type) [Field Ω] [IsAlgClosed Ω]
    [Algebra (originalFieldGeometricScheme k κ s).functionField Ω]
    [IsAlgClosure (originalFieldGeometricScheme k κ s).functionField Ω] :
    let : Algebra k Ω := rationalConfigurationBaseAmbientAlgebra k κ s Ω
    rationalConfigurationArithmeticBasePoint k κ s Ω ≫ (rationalConfigurationOpen s).ι ≫ π k 1 =
      ξ k Ω := by
  intro a
  let X := (rationalConfigurationOpen s : Scheme)
  let f := (rationalConfigurationOpen s).ι ≫ π k 1
  let : Algebra X.functionField Ω := rationalConfigurationOriginalAmbientAlgebra k κ s Ω
  have h := rationalConfigurationOriginalField_suppliers k κ s Ω
  have hpoint : rationalConfigurationArithmeticBasePoint k κ s Ω =
      X.genericExtensionMorphism Ω := h.2.2.2.2.2.1
  exact (congrArg (· ≫ f) hpoint).trans h.2.2.2.2.2.2.1

private theorem exists_retained_repointing_of_label_ratio
    {P Q : Type u} {Γ : Type v} [Group Γ] [TopologicalSpace Γ]
    [Group P] [TopologicalSpace P] [IsTopologicalGroup P] [T2Space P]
    [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [T2Space Q]
    (p : ℕ) [Fact p.Prime] (q : P →ₜ* Γ) (r : Q →ₜ* Γ)
    [CompactSpace q.toMonoidHom.ker] [CompactSpace r.toMonoidHom.ker]
    (T : P ≃ₜ* Q) (δ : Γ) (hSurj : Function.Surjective r)
    (hLabel : ∀ z, r (T z) = δ * q z * δ⁻¹) :
    let q' := arithmeticProPMetabelianProjection p q
    let r' := arithmeticProPMetabelianProjection p r
    ∃ c : ArithmeticProPMetabelianQuotient p r, r' c = δ⁻¹ ∧
      ∃ α : OverQuotientEquiv q'.toMonoidHom r'.toMonoidHom, ∀ z,
        α.val (arithmeticProPMetabelianMk p q z) =
          c * arithmeticProPMetabelianMk p r (T z) * c⁻¹ := by
  intro q' r'
  obtain ⟨c, hc, hMark⟩ :=
    exists_innerCorrection_strict_quotient T q.toMonoidHom r.toMonoidHom hSurj δ hLabel
  let α : OverQuotientEquiv q.toMonoidHom r.toMonoidHom :=
    ⟨innerCorrectedGroupEquiv T c, hMark⟩
  refine ⟨arithmeticProPMetabelianMk p r c, hc, α.proPMetabelian p q r, fun z => ?_⟩
  change arithmeticProPMetabelianCongr p q r α.val α.property
    (arithmeticProPMetabelianMk p q z) = _
  rw [arithmeticProPMetabelianCongr_apply_mk]
  change arithmeticProPMetabelianMk p r (c * T z * c⁻¹) = _
  rw [map_mul, map_mul, map_inv]

private theorem exists_chart_geometric_path
    {K F Ω Λ : Type} [Field K] [CharZero K] [IsAlgClosed K]
    [Field F] [Algebra K F] [Field Ω] [Field Λ] [IsAlgClosed Ω] [IsAlgClosed Λ]
    (M : CurveModel K F) {V : Scheme} [IsIntegral V] [CompactSpace V]
    (j : V ⟶ M.C) [IsOpenImmersion j] (hj : DenseRange j)
    [Algebra V.functionField Ω] [Algebra V.functionField Λ]
    [IsAlgClosure V.functionField Ω] [IsAlgClosure V.functionField Λ] :
  let coord := (j.functionFieldMap hj).comp M.ffEquiv.toRingHom
  let coordinate := M.ffEquiv.trans j.functionFieldRingEquivOfIsOpenImmersion
  let : Algebra F V.functionField := coord.toAlgebra
  let : Algebra F Ω := ((algebraMap V.functionField Ω).comp coord).toAlgebra
  let : Algebra F Λ := ((algebraMap V.functionField Λ).comp coord).toAlgebra
  let : Algebra K Ω := ((algebraMap F Ω).comp (algebraMap K F)).toAlgebra
  let : Algebra K Λ := ((algebraMap F Λ).comp (algebraMap K F)).toAlgebra
  let : IsScalarTower F V.functionField Ω := IsScalarTower.of_algebraMap_eq' rfl
  let : IsScalarTower F V.functionField Λ := IsScalarTower.of_algebraMap_eq' rfl
  let : IsScalarTower K F Ω := IsScalarTower.of_algebraMap_eq' rfl
  let : IsScalarTower K F Λ := IsScalarTower.of_algebraMap_eq' rfl
  let : CharZero F := Algebra.charZero_of_charZero (R := K) (A := F)
  let : CharZero V.functionField := Algebra.charZero_of_charZero (R := F) (A := V.functionField)
  let : IsAlgClosure F Ω := modelFieldChart_isAlgClosure coordinate
  let : IsAlgClosure F Λ := modelFieldChart_isAlgClosure coordinate
  let Q := M.boundaryNormalizationPrimes (Ω := Ω) j
  let R := M.boundaryNormalizationPrimes (Ω := Λ) j
  let : ∀ v, (Q v).IsMaximal := M.boundaryNormalizationPrimes_isMaximal (Ω := Ω) j
  let : ∀ v, (R v).IsMaximal := M.boundaryNormalizationPrimes_isMaximal (Ω := Λ) j
  let : IsSepClosure V.functionField Ω := inferInstance
  let : IsSepClosure V.functionField Λ := inferInstance
  let : IsSepClosure F Ω := inferInstance
  let : IsSepClosure F Λ := inferInstance
  let hf := RingHom.algebraMap_toAlgebra coord
  let x := V.genericExtensionMorphism Ω
  let y := V.genericExtensionMorphism Λ
  ∃ (a : Λ ≃ₐ[K] Ω) (hpt : Spec.map (CommRingCat.ofHom a.toRingEquiv.toRingHom) ≫ y = x),
    let E := Scheme.Spec.mapIso a.toRingEquiv.toCommRingCatIso.op
    let S := fiberSourceIso y E ≪≫ eqToIso (congrArg fiber hpt)
    ∀ (v : M.openBoundaryPlaces j) (w : (primeToRootsSystem K K).inverseLimit),
      TopologicalAbelianization.mk _ (S.symm.conjAut (boundaryPlaceInertiaLift M j hj hf Q v w)) =
        boundaryPlaceInertiaHom M j hj hf R v w := by
  intro coord coordinate fieldAlgebra ambientΩ ambientΛ constΩ constΛ
    towerFΩ towerFΛ towerKΩ towerKΛ charF charV closureFΩ closureFΛ Q R maxQ maxR
    sepVΩ sepVΛ sepFΩ sepFΛ hf x y
  exact exists_identityChart_geometric_repointing M j hj Q R

/-- The actual normalized rational configuration at two ambient points
admits a strictly marked comparison. On each primary boundary class it
acts by the inverse chosen-label ratio, with the same roots identification. -/
theorem exists_rationalConfiguration_marked_ambient_repointing
    (k κ : Type) [Field k] [CharZero k] [Field.FG k]
    [Field κ] [CharZero κ] [IsAlgClosed κ] [Algebra k κ] [IsAlgClosure k κ]
    (s : Finset (Projectivization k (k × k))) (hs : 3 ≤ s.card)
    (Ω Λ : Type) [Field Ω] [Field Λ] [IsAlgClosed Ω] [IsAlgClosed Λ]
    [Algebra (originalFieldGeometricScheme k κ s).functionField Ω]
    [Algebra (originalFieldGeometricScheme k κ s).functionField Λ]
    [IsAlgClosure (originalFieldGeometricScheme k κ s).functionField Ω]
    [IsAlgClosure (originalFieldGeometricScheme k κ s).functionField Λ]
    (ell : ℕ) [Fact ell.Prime]
    (e : Multiplicative ℤ_[ell] ≃ₜ*
      ((primeToRootsSystem κ κ).inverseLimit ⧸
        proCResidualCore (FiniteGroupClass.pGroup ell) (primeToRootsSystem κ κ).inverseLimit)) :
    let : Algebra k Ω := rationalConfigurationBaseAmbientAlgebra k κ s Ω
    let : Algebra k Λ := rationalConfigurationBaseAmbientAlgebra k κ s Λ
    let : Algebra κ Ω := rationalConfigurationConstantAmbientAlgebra k κ s Ω
    let : Algebra κ Λ := rationalConfigurationConstantAmbientAlgebra k κ s Λ
    let : IsScalarTower k κ Ω := (rationalConfigurationAmbient_scalarTowers k κ s Ω).2.2.2.2.1
    let : IsScalarTower k κ Λ := (rationalConfigurationAmbient_scalarTowers k κ s Λ).2.2.2.2.1
    let δ := sharedKummerArithmeticLabel k κ Λ * (sharedKummerArithmeticLabel k κ Ω)⁻¹
    let q := rationalConfigurationRetainedProjection k κ s Ω ell
    let r := rationalConfigurationRetainedProjection k κ s Λ ell
    let E₁ := rationalConfigurationRetainedKernelEquiv k κ s Ω ell
    let E₂ := rationalConfigurationRetainedKernelEquiv k κ s Λ ell
    let u := cyclotomicCharacter κ ell (δ⁻¹).toRingEquiv
    ∃ α : OverQuotientEquiv q.toMonoidHom r.toMonoidHom,
      let αK := kernelContinuousMulEquiv α.val q.toMonoidHom r.toMonoidHom α.property
      ∀ (v : (projectiveLineRatFuncModel κ).openBoundaryPlaces
          (rationalConfigurationBaseChangeChart k κ s)) (z : ℤ_[ell]),
        let a := (rationalConfigurationMetabelianBoundaryParameter k κ s hs Ω ell v).val
        let b := (rationalConfigurationMetabelianBoundaryParameter k κ s hs Λ ell v).val
        TopologicalAbelianization.mk _ (αK (E₁ (a (e (Multiplicative.ofAdd z))))) =
          TopologicalAbelianization.mk _ (E₂ (b (e (Multiplicative.ofAdd (u.val * z))))) := by
  intro kkΩ kkΛ kΩ kΛ towerΩ towerΛ δ q r E₁ E₂ u
  let : Algebra k Ω := kkΩ
  let : Algebra k Λ := kkΛ
  let : Algebra κ Ω := kΩ
  let : Algebra κ Λ := kΛ
  let : IsScalarTower k κ Ω := towerΩ
  let : IsScalarTower k κ Λ := towerΛ
  let f := (rationalConfigurationOpen s).ι ≫ π k 1
  let A := Spec.algebraMap k κ
  let V := originalFieldGeometricScheme k κ s
  let M := projectiveLineRatFuncModel κ
  let j : V ⟶ M.C := rationalConfigurationBaseChangeChart k κ s
  let : IsOpenImmersion j := rationalConfigurationBaseChangeChart_isOpenImmersion k κ s
  let : IsIntegral V := rationalConfigurationBaseChange_isIntegral k κ s
  let : CompactSpace V := rationalConfigurationBaseChange_compactSpace k κ s
  let : GeometricallyConnected f := rationalConfigurationOpen_geometricallyConnected k s
  let : CharZero V.functionField := Algebra.charZero_of_charZero (R := κ) (A := V.functionField)
  let aFΩ : Algebra (RatFunc κ) Ω := rationalConfigurationGeometricAmbientAlgebra k κ s Ω
  let aFΛ : Algebra (RatFunc κ) Λ := rationalConfigurationGeometricAmbientAlgebra k κ s Λ
  let tFΩ : IsScalarTower (RatFunc κ) V.functionField Ω := IsScalarTower.of_algebraMap_eq' rfl
  let tFΛ : IsScalarTower (RatFunc κ) V.functionField Λ := IsScalarTower.of_algebraMap_eq' rfl
  let tKΩ : IsScalarTower κ (RatFunc κ) Ω := IsScalarTower.of_algebraMap_eq' rfl
  let tKΛ : IsScalarTower κ (RatFunc κ) Λ := IsScalarTower.of_algebraMap_eq' rfl
  let : IsAlgClosure (RatFunc κ) Ω := rationalConfigurationAmbient_isAlgClosure_geometric k κ s Ω
  let : IsAlgClosure (RatFunc κ) Λ := rationalConfigurationAmbient_isAlgClosure_geometric k κ s Λ
  let sepFΩ : IsSepClosure (RatFunc κ) Ω := inferInstance
  let sepFΛ : IsSepClosure (RatFunc κ) Λ := inferInstance
  let sepVΩ : IsSepClosure V.functionField Ω := inferInstance
  let sepVΛ : IsSepClosure V.functionField Λ := inferInstance
  let tfΩ : Module.IsTorsionFree V.functionField Ω := DivisionSemiring.to_moduleIsTorsionFree
  let tfΛ : Module.IsTorsionFree V.functionField Λ := DivisionSemiring.to_moduleIsTorsionFree
  let aO : ∀ v : M.openBoundaryPlaces j, Algebra v.val.toValuationSubring Ω :=
    fun v => Algebra.ofSubsemiring v.val.toValuationSubring
  let aL : ∀ v : M.openBoundaryPlaces j, Algebra v.val.toValuationSubring Λ :=
    fun v => Algebra.ofSubsemiring v.val.toValuationSubring
  let tO : ∀ v : M.openBoundaryPlaces j, IsScalarTower v.val.toValuationSubring (RatFunc κ) Ω :=
    fun _ => IsScalarTower.of_algebraMap_eq' rfl
  let tL : ∀ v : M.openBoundaryPlaces j, IsScalarTower v.val.toValuationSubring (RatFunc κ) Λ :=
    fun _ => IsScalarTower.of_algebraMap_eq' rfl
  let cO : ∀ v : M.openBoundaryPlaces j, IsScalarTower κ v.val.toValuationSubring Ω :=
    fun v => IsScalarTower.to₁₂₄ κ v.val.toValuationSubring (RatFunc κ) Ω
  let cL : ∀ v : M.openBoundaryPlaces j, IsScalarTower κ v.val.toValuationSubring Λ :=
    fun v => IsScalarTower.to₁₂₄ κ v.val.toValuationSubring (RatFunc κ) Λ
  let Q := M.boundaryNormalizationPrimes (Ω := Ω) j
  let R := M.boundaryNormalizationPrimes (Ω := Λ) j
  let maxQ : ∀ v, (Q v).IsMaximal := M.boundaryNormalizationPrimes_isMaximal (Ω := Ω) j
  let maxR : ∀ v, (R v).IsMaximal := M.boundaryNormalizationPrimes_isMaximal (Ω := Λ) j
  have hj : DenseRange j := rationalConfigurationBaseChangeChart_denseRange k κ s
  have hf := rationalConfigurationGeometricFunctionFieldEquiv_hfield k κ s
  let hRepoint := exists_chart_geometric_path (Ω := Ω) (Λ := Λ) M j hj
  let a₀ := hRepoint.choose
  let a : Λ ≃ₐ[κ] Ω :=
    AlgEquiv.ofRingEquiv (f := a₀.toRingEquiv) (fun c => a₀.commutes c)
  let hpt₀ := hRepoint.choose_spec.choose
  have hInertia := hRepoint.choose_spec.choose_spec
  let x := V.genericExtensionMorphism Ω
  let y := V.genericExtensionMorphism Λ
  let p := Limits.pullback.snd A f
  let xA := rationalConfigurationArithmeticBasePoint k κ s Ω
  let yA := rationalConfigurationArithmeticBasePoint k κ s Λ
  let E := Scheme.Spec.mapIso a.toRingEquiv.toCommRingCatIso.op
  have hptA : E.hom ≫ yA = xA :=
    (Category.assoc E.hom y p).symm.trans (congrArg (· ≫ p) hpt₀)
  let S := fiberSourceIso y E ≪≫ eqToIso (congrArg fiber hpt₀)
  let T := fiberSourceIso yA E ≪≫ eqToIso (congrArg fiber hptA)
  let qX := rationalConfigurationArithmeticProjection k κ s Ω
  let qY := rationalConfigurationArithmeticProjection k κ s Λ
  have hx := rationalConfiguration_arithmetic_base_eq k κ s Ω
  have hy := rationalConfiguration_arithmetic_base_eq k κ s Λ
  have hLabel (z : Aut (fiber xA)) : qY (T.symm.conjAut z) = δ * qX z * δ⁻¹ :=
    arithmeticFundamentalGroupHom_reverse_source_path_label k κ Ω Λ f xA yA a hptA hx hy z
  have hSurj : Function.Surjective qY := arithmeticFundamentalGroupHom_surjective k κ f yA
  let αPath := continuousConjAut T.symm
  let correct := exists_retained_repointing_of_label_ratio ell qX qY
  let withPath := correct αPath δ hSurj
  let correction := withPath hLabel
  obtain ⟨cR, hc, αR, hActRep⟩ := correction
  let α : OverQuotientEquiv q.toMonoidHom r.toMonoidHom := αR
  refine ⟨α, ?_⟩
  intro αK v z a₁ b₂
  let t := e (Multiplicative.ofAdd z)
  let w := Quotient.out t
  have hw := Quotient.out_eq' t
  let lift := boundaryPlaceInertiaLift M j hj hf Q
  let atPlace := lift v
  let zX := atPlace w
  let zY := S.symm.conjAut zX
  have hGeo : T.symm.conjAut (fundamentalGroupHom p x zX) = fundamentalGroupHom p y zY := by
    apply T.conjAut.injective
    exact (T.conjAut.apply_symm_apply _).trans
      ((fundamentalGroupHom_source_path_conj p y x E hpt₀ hptA zY).trans
        (congrArg (fundamentalGroupHom p x) (S.conjAut.apply_symm_apply zX))).symm
  let bY := proPMetabelianMk ell (Aut (fiber y)) zY
  have hRoot : metabelianAbelianProjection _ bY =
      metabelianAbelianProjection _ (b₂ (e (Multiplicative.ofAdd z))) := by
    have hAb : TopologicalAbelianization.mk _ zY = boundaryPlaceInertiaHom M j hj hf R v w :=
      hInertia v w
    let B := rationalConfigurationPrimaryBoundaryHom k κ s Λ ell v
    have hB := rationalConfigurationPrimaryBoundaryHom_apply_mk k κ s Λ ell v w
    have hb := (rationalConfigurationMetabelianBoundaryParameter k κ s hs Λ ell v).property.2.1
      (e (Multiplicative.ofAdd z))
    exact (congrArg (TopologicalAbelianization.map
      (rationalConfigurationProPProjection k κ s Λ ell)) hAb).trans
        (hB.symm.trans ((congrArg B hw).trans hb.symm))
  let K := r.toMonoidHom.ker
  have hRaw : TopologicalAbelianization.mk K (E₂ bY) =
      TopologicalAbelianization.mk K (E₂ (b₂ (e (Multiplicative.ofAdd z)))) :=
    kernelAbelian_eq_of_metabelianPrimary_eq E₂ _ _ hRoot
  have hLift' (u₀ : Aut (fiber y)) :
      (E₂ (proPMetabelianMk ell (Aut (fiber y)) u₀)).val =
        arithmeticProPMetabelianMk ell qY (fundamentalGroupHom p y u₀) := rfl
  have hbX : (E₁ (a₁ (e (Multiplicative.ofAdd z)))).val =
      arithmeticProPMetabelianMk ell qX (fundamentalGroupHom p x zX) := by
    have hAtW := rationalConfigurationMetabelianBoundaryParameter_arithmetic_mk k κ s hs Ω ell v w
    exact (congrArg (fun t => (E₁ (a₁ t)).val) hw.symm).trans hAtW
  have hAct : αK (E₁ (a₁ (e (Multiplicative.ofAdd z)))) =
      Subgroup.conjNormalContinuousMulEquiv K cR (E₂ bY) := by
    apply Subtype.ext
    change αR.val (E₁ (a₁ (e (Multiplicative.ofAdd z)))).val = cR * (E₂ bY).val * cR⁻¹
    have hPoint := hActRep (fundamentalGroupHom p x zX)
    have hTransport := congrArg (fun w => cR * arithmeticProPMetabelianMk ell qY w * cR⁻¹) hGeo
    have hTarget := congrArg (fun w => cR * w * cR⁻¹) (hLift' zY).symm
    exact (congrArg αR.val hbX).trans (hPoint.trans (hTransport.trans hTarget))
  let atParameter (a : ℤ_[ell]) := (E₂ (b₂ (e (Multiplicative.ofAdd a)))).val
  have hCuspAction : ∃ d, r d = δ⁻¹ ∧
      ∀ a : ℤ_[ell], d * atParameter a * d⁻¹ = atParameter (u.val * a) :=
    rationalConfiguration_cusp_parameter_cyclotomic k κ s hs Λ ell v δ⁻¹ e
  let d := hCuspAction.choose
  have hd := hCuspAction.choose_spec.1
  have hD := hCuspAction.choose_spec.2
  have hEqLabel : r cR = r d := hc.trans hd.symm
  have hAbAct := primary_conjugation_eq_of_same_arithmetic_label r.toMonoidHom cR d hEqLabel
    (E₂ bY) (E₂ (b₂ (e (Multiplicative.ofAdd z)))) hRaw
  have hD' : Subgroup.conjNormalContinuousMulEquiv K d (E₂ (b₂ (e (Multiplicative.ofAdd z)))) =
      E₂ (b₂ (e (Multiplicative.ofAdd (u.val * z)))) := Subtype.ext (hD z)
  exact (congrArg (TopologicalAbelianization.mk K) hAct).trans
    (hAbAct.trans (congrArg (TopologicalAbelianization.mk K) hD'))

end AnabelianGeometry.WeightFiltration

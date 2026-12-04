/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.GeometricBoundaryCount
public import Nyll.AnabelianGeometry.WeightFiltration.ArithmeticOpenTateComparison
public import Nyll.AnabelianGeometry.WeightFiltration.BoundaryInertia.SmallBoundaryAbelianization
public import Nyll.AnabelianGeometry.WeightFiltration.BoundaryInertia.TameOriginalBoundaryChart
public import Nyll.EtaleFundamentalGroups.GeometricFiber.GeometricKernelNaturality

/-! # The original once-punctured curve and its full Tate module -/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicCurve
open AlgebraicGeometry AlgebraicGeometry.FiniteEtale AlgebraicGeometry.RelPicard
open AlgebraicGeometry.SmoothProperCurve NeronModelInfra GoodReductionJacobian
open EtaleFundamentalGroups EtaleFundamentalGroups.Tame
open ProCGroups.Abelian

namespace AnabelianGeometry.WeightFiltration

/-- The given one-point complement has the same equivariant full Tate
comparison as its proper model, at the literal geometric generic point. -/
theorem exists_singlePuncture_arithmetic_fullTate_equiv
    (k K : Type) [Field k] [Field K] [IsAlgClosed K] [CharZero K]
    [Algebra k K] [IsSepClosure k K]
    {C U : Scheme} [IsIntegral U] [CompactSpace U] [QuasiSeparatedSpace U]
    (c : C ⟶ Spec (.of k)) [IsProper c] [SmoothOfRelativeDimension 1 c]
    [GeometricallyIntegral c]
    (ε : SchemeHomOver (𝟙 (Spec (.of k))) c)
    (D : RelativePic0Designation k c)
    (hD : RepresentsRelSubPic c ε (algEquivZeroCut c ε) D)
    [Smooth D.toBase] [IsProper D.toBase] [GeometricallyConnected D.toBase]
    (j : U ⟶ C) [IsOpenImmersion j]
    (hBoundary : (Set.range j)ᶜ = ({ε.val (IsLocalRing.closedPoint k)} : Set C)) :
    let β := Spec.algebraMap k K
    let V := pullback β (j ≫ c)
    let : IsIntegral V := originalGeometricOpen_isIntegral k K c j
    let G := RepresentsRelSubPic.relativeGroupLaw (P := algEquivZeroGroupCut c ε) hD
    let hc : G.IsCommutative :=
      RepresentsRelSubPic.relativeGroupLaw_isCommutative (P := algEquivZeroGroupCut c ε) hD
    ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω]
      [Algebra V.functionField Ω] [IsSepClosure V.functionField Ω],
    let x := V.genericExtensionMorphism Ω
    ∃ A : TopologicalAbelianization (π₁ᵉᵗ(x)) ≃ₜ*
        Multiplicative (ProCGroups.FullTateModule (G.AlgPoints hc K)),
      ∀ (σ : Gal(K/k)) (z : TopologicalAbelianization (π₁ᵉᵗ(x))),
        A (geometricAbelianGaloisAction k K U (j ≫ c) x σ z) =
          ProCGroups.FullTateModule.mapHom
            (RelativeGroupLaw.AlgPoints.map (L := G) (hc := hc) σ.toAlgHom) (A z) := by
  intro β V hV G hc Ω hΩ hΩclosed hΩalg hΩsep x
  let Y := pullback β c
  let cK := pullback.fst β c
  let jK := coefficientModelMap β c j
  let M := originalGeometricOpenPairModel k K c j
  let : IsIntegral Y := originalGeometricProper_isIntegral k K c
  let : IsOpenImmersion jK := originalGeometricOpen_isOpenImmersion k K c j
  let : SmoothOfRelativeDimension 1 cK := originalGeometricProper_smooth k K c
  let : SmoothOfRelativeDimension 1 (jK ≫ cK) := smoothOfRelativeDimension_comp 0 1 jK cK
  let : IsCurveOver K V.functionField :=
    isCurveOver_of_isIntegral_of_smoothOfRelativeDimension_one (jK ≫ cK)
      (RingEquiv.refl _) (fun _ => rfl)
  let : Algebra.EssFiniteType K V.functionField := essFiniteType_functionField (jK ≫ cK)
  let : CompactSpace V := QuasiCompact.compactSpace_of_compactSpace
    (pullback.snd β (j ≫ c))
  let εK : SchemeHomOver (𝟙 (Spec (.of K))) M.toBase :=
    ⟨pullback.lift (𝟙 _) (β ≫ ε.val)
      (by rw [Category.id_comp, Category.assoc, ε.property, Category.comp_id]),
      pullback.lift_fst _ _ _⟩
  have hCard := AnabelianGeometry.FiniteField.geometricBoundary_card_eq_one_of_boundary_singleton
    k K c j ε.val ε.property hBoundary
  let jM : V ⟶ M.C := jK
  let : IsOpenImmersion jM := inferInstanceAs (IsOpenImmersion jK)
  have hBoundaryK : Nat.card (M.openBoundaryPlaces jM) ≤ 1 :=
    ((Nat.card_congr (originalGeometricBoundaryEquiv k K c j)).symm.trans hCard).le
  obtain ⟨E, hE⟩ := exists_compactificationAbelianEquiv_of_boundaryCard_le_one M εK
    jM jM.denseRange_of_isOpenImmersion hBoundaryK x
  obtain ⟨T, hT⟩ := exists_arithmetic_fullTate_equiv_at_open_generic
    (K := K) c ε D hD V jK Ω
  let : CompactSpace C := QuasiCompact.compactSpace_of_compactSpace c
  let : QuasiSeparatedSpace C := quasiSeparatedSpace_of_quasiSeparated c
  refine ⟨E.trans T, fun σ z => ?_⟩
  have hEquiv : E (geometricAbelianGaloisAction k K U (j ≫ c) x σ z) =
      geometricAbelianGaloisAction k K C c (x ≫ jK) σ (E z) := by
    rw [hE, hE]
    exact geometricAbelianGaloisAction_baseChange_map k K j c x σ z
  exact (congrArg T hEquiv).trans (hT σ (E z))

end AnabelianGeometry.WeightFiltration

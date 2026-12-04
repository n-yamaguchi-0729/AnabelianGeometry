/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.GeometricBoundaryCount
public import Nyll.AnabelianGeometry.WeightFiltration.BoundaryInertia.SmallBoundaryAbelianization
public import Nyll.AnabelianGeometry.WeightFiltration.BoundaryInertia.TameOriginalBoundaryChart
public import Nyll.EtaleFundamentalGroups.GeometricFiber.GeometricKernelNaturality

/-! # The geometric abelianization of a curve with one rational puncture -/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicCurve
open AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open AlgebraicGeometry.SmoothProperCurve NeronModelInfra
open EtaleFundamentalGroups EtaleFundamentalGroups.Tame
open ProCGroups.Abelian

namespace AnabelianGeometry.WeightFiltration

/-- The actual inclusion into a proper curve across a single rational
puncture induces an equivariant isomorphism on geometric abelianizations
at every given geometric point. -/
theorem exists_singlePuncture_geometricAbelianEquiv
    (k K : Type) [Field k] [Field K] [IsAlgClosed K] [CharZero K]
    [Algebra k K] [IsSepClosure k K]
    {C U : Scheme} [IsIntegral U] [CompactSpace U] [QuasiSeparatedSpace U]
    (c : C ⟶ Spec (.of k)) [IsProper c] [SmoothOfRelativeDimension 1 c]
    [GeometricallyIntegral c]
    (ε : SchemeHomOver (𝟙 (Spec (.of k))) c)
    (j : U ⟶ C) [IsOpenImmersion j]
    (hBoundary : (Set.range j)ᶜ = ({ε.val (IsLocalRing.closedPoint k)} : Set C)) :
    let β := Spec.algebraMap k K
    let V := pullback β (j ≫ c)
    let : IsIntegral V := originalGeometricOpen_isIntegral k K c j
    let : CompactSpace C := QuasiCompact.compactSpace_of_compactSpace c
    let : QuasiSeparatedSpace C := quasiSeparatedSpace_of_quasiSeparated c
    ∀ {Ω : Type} [Field Ω] [IsSepClosed Ω] (x : Spec (.of Ω) ⟶ V),
    let jK := coefficientModelMap β c j
    ∃ E : TopologicalAbelianization (π₁ᵉᵗ(x)) ≃ₜ*
        TopologicalAbelianization (π₁ᵉᵗ(x ≫ jK)),
      (∀ z, E z = TopologicalAbelianization.map (fundamentalGroupHom jK x) z) ∧
      ∀ (σ : Gal(K/k)) (z : TopologicalAbelianization (π₁ᵉᵗ(x))),
        E (geometricAbelianGaloisAction k K U (j ≫ c) x σ z) =
          geometricAbelianGaloisAction k K C c (x ≫ jK) σ (E z) := by
  intro β V hV hC hCSep Ω hΩ hClosed x jK
  let Y := pullback β c
  let cK := pullback.fst β c
  let M := originalGeometricOpenPairModel k K c j
  let : IsIntegral Y := originalGeometricProper_isIntegral k K c
  let : IsOpenImmersion jK := originalGeometricOpen_isOpenImmersion k K c j
  let : SmoothOfRelativeDimension 1 cK := originalGeometricProper_smooth k K c
  let : SmoothOfRelativeDimension 1 (jK ≫ cK) := smoothOfRelativeDimension_comp 0 1 jK cK
  let : IsCurveOver K V.functionField :=
    isCurveOver_of_isIntegral_of_smoothOfRelativeDimension_one (jK ≫ cK)
      (RingEquiv.refl _) (fun _ => rfl)
  let : Algebra.EssFiniteType K V.functionField := essFiniteType_functionField (jK ≫ cK)
  let : CompactSpace V := QuasiCompact.compactSpace_of_compactSpace (pullback.snd β (j ≫ c))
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
  obtain ⟨E₀, hE₀⟩ := exists_compactificationAbelianEquiv_of_boundaryCard_le_one M εK
    jM jM.denseRange_of_isOpenImmersion hBoundaryK x
  let E : TopologicalAbelianization (π₁ᵉᵗ(x)) ≃ₜ*
      TopologicalAbelianization (π₁ᵉᵗ(x ≫ jK)) := E₀
  have hE (z : TopologicalAbelianization (π₁ᵉᵗ(x))) :
      E z = TopologicalAbelianization.map (fundamentalGroupHom jK x) z := hE₀ z
  refine ⟨E, hE, fun σ z => ?_⟩
  rw [hE, hE]
  exact geometricAbelianGaloisAction_baseChange_map k K j c x σ z

end AnabelianGeometry.WeightFiltration

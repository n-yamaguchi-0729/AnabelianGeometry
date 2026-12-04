/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.GeometricFundamentalGroup.CurveConstantMixed
public import Nyll.AnabelianGeometry.WeightFiltration.MarkedModels.TameGenericMarking

/-! # Mixed and abelian coordinates at the marked original generic point -/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.PreGaloisCategory
open AlgebraicGeometry AlgebraicGeometry.FiniteEtale AlgebraicGeometry.SmoothProperCurve
open EtaleFundamentalGroups EtaleFundamentalGroups.Tame ProCGroups.Abelian
open ProCGroups.Abelian.MixedAbelianProSigma AnabelianGeometry.GeometricFundamentalGroup

namespace AnabelianGeometry.WeightFiltration

/-- A literal Cartesian coefficient projection gives mixed and abelian
comparisons at the original marked generic point, compatible with every
commuting coefficient action by the same specified fibre comparison. -/
theorem exists_markedGenericMixedAndAbelianComparison
    (F K L : Type) [Field F] [Field K] [Field L] [CharZero K]
    [Algebra F K] [IsSepClosure F K] [IsAlgClosed K] [IsAlgClosed L] [Algebra K L]
    {C U W : Scheme} [IsIntegral C] [IsIntegral U] [ConnectedSpace W]
    (c : C ⟶ Spec (.of F)) [IsProper c] [SmoothOfRelativeDimension 1 c]
    [GeometricallyIntegral c] (i : U ⟶ C) [IsOpenImmersion i] :
    let β := Spec.algebraMap F K
    let V := pullback β (i ≫ c)
    ∀ [IsIntegral V] [CompactSpace V] (m : TameGenericMarking F K (i ≫ c))
      (P : W ⟶ V) (w : W ⟶ Spec (.of L)),
      IsPullback w P (Spec.algebraMap K L) (pullback.fst β (i ≫ c)) →
    ∀ {Ω : Type} [Field Ω] [IsSepClosed Ω] (x : Spec (.of Ω) ⟶ W) (sigma : Set ℕ),
    let Λ := SeparableClosure U.functionField
    let _ : Algebra V.functionField Λ := m.fieldAlgebra
    let y := V.genericExtensionMorphism Λ
    let G := π₁ᵉᵗ(x)
    let H := π₁ᵉᵗ(y)
    ∃ (M : MixedAbelianProSigma.Quotient (G := G) sigma ≃ₜ*
          MixedAbelianProSigma.Quotient (G := H) sigma)
      (E : TopologicalAbelianization G ≃ₜ* TopologicalAbelianization H)
      (t : fiber (x ≫ P) ≅ fiber y),
      (∀ v : G, M (MixedAbelianProSigma.mk sigma v) =
        MixedAbelianProSigma.mk sigma (t.conjAut (fundamentalGroupHom P x v))) ∧
      (∀ v : TopologicalAbelianization G,
        TopologicalAbelianization.congr M (TopologicalAbelianization.map
          (MixedAbelianProSigma.mk sigma) v) =
        TopologicalAbelianization.map (MixedAbelianProSigma.mk sigma) (E v)) ∧
      ∀ (a : W ⟶ W) (b : V ⟶ V), a ≫ P = P ≫ b →
        ∀ (r : fiber (x ≫ a) ≅ fiber x) (s : fiber (y ≫ b) ≅ fiber y),
        let A := (ContinuousMonoidHom.toContinuousMonoidHom (continuousConjAut r)).comp
          (fundamentalGroupHom a x)
        let B := (ContinuousMonoidHom.toContinuousMonoidHom (continuousConjAut s)).comp
          (fundamentalGroupHom b y)
        (∀ v, E (TopologicalAbelianization.map A v) = TopologicalAbelianization.map B (E v)) ∧
        ∃ z, ∀ v, M (MixedAbelianProSigma.map sigma A v) =
          z * MixedAbelianProSigma.map sigma B (M v) * z⁻¹ := by
  intro β V hV hCompact m P w hP Ω hΩ hΩsep x sigma Λ hΛ y G H
  let cK := pullback.fst β c
  let iK := coefficientModelMap β c i
  let : IsIntegral (pullback β c) := originalGeometricProper_isIntegral F K c
  let : IsProper cK := originalGeometricProper_isProper F K c
  let : SmoothOfRelativeDimension 1 cK :=
    MorphismProperty.of_isPullback (P := @SmoothOfRelativeDimension 1)
      (IsPullback.of_hasPullback β c).flip inferInstance
  let : IsOpenImmersion iK := originalGeometricOpen_isOpenImmersion F K c i
  have hiK : iK ≫ cK = pullback.fst β (i ≫ c) := pullback.lift_fst _ _ _
  have hCart : IsPullback w P (Spec.algebraMap K L) (iK ≫ cK) := hiK.symm ▸ hP
  obtain ⟨t⟩ := nonempty_fiber_iso (x ≫ P) y
  obtain ⟨M, E, hRep, _, hAb, hAct⟩ :=
    exists_mixedAndAbelianEquiv_constantExtension_coefficientActions sigma K L cK iK P w hCart x y t
  exact ⟨M, E, t, hRep, hAb, fun a b h r s => hAct a b h.symm r s⟩

end AnabelianGeometry.WeightFiltration

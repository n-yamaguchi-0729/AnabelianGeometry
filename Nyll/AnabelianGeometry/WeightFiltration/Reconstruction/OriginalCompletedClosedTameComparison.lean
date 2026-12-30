/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.CoverComparison.TameAbelianOpenPairIso
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.ClosedMarkedPairIso
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.OriginalCompletedMarkedFrobeniusSquares

/-! # The original tame abelianization of the completed complement -/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open IsLocalRing EtaleFundamentalGroups EtaleFundamentalGroups.Tame ProCGroups.Abelian

namespace AnabelianGeometry.WeightFiltration

/-- The actual completed complement and the original geometric residue open
have the same tame abelianization, with their indicated étale representatives. -/
theorem exists_originalCompletedClosedTameAbelianComparison
    {R O : Type} [CommRing R] [CommRing O] [IsLocalRing R] [IsLocalRing O]
    [IsAlgClosed (ResidueField O)] [Algebra (ResidueField R) (ResidueField O)]
    (i : R →+* O) [IsLocalHom i]
    (hi : algebraMap (ResidueField R) (ResidueField O) = ResidueField.map i)
    {C X W : Scheme} (c : C ⟶ Spec (.of R)) [IsProper c]
    [SmoothOfRelativeDimension 1 c] [GeometricallyConnected c]
    (j : X ⟶ C) [IsOpenImmersion j] :
    let b := Spec.map (CommRingCat.ofHom i)
    let cO := pullback.snd c b
    ∀ (l : W ⟶ pullback c b) [IsOpenImmersion l] (a : W ⟶ X),
    IsPullback (l ≫ cO) a b (j ≫ c) → l ≫ pullback.fst c b = a ≫ j →
    let s := Spec.map (CommRingCat.ofHom (residue R))
    let sO := Spec.map (CommRingCat.ofHom (residue O))
    let β := Spec.algebraMap (ResidueField R) (ResidueField O)
    let c₀ := pullback.fst s c
    let c₁ := pullback.snd c₀ β
    let d := pullback.snd cO sO
    let X₀ := pullback β (coefficientModelMap s c j ≫ c₀)
    let X₁ := pullback sO (l ≫ cO)
    let j₀ := coefficientModelMap β c₀ (coefficientModelMap s c j) ≫
      (pullbackSymmetry β c₀).hom
    let j₁ := coefficientModelMap sO cO l ≫ (pullbackSymmetry sO cO).hom
    ∃ (J : X₁ ≅ X₀) (E : pullback cO sO ≅ pullback c₀ β)
      (_ : IsIntegral (pullback c₀ β)) (_ : IsIntegral (pullback cO sO))
      (_ : SmoothOfRelativeDimension 1 c₁) (_ : SmoothOfRelativeDimension 1 d)
      (_ : IsOpenImmersion j₀) (_ : IsOpenImmersion j₁),
      E.hom ≫ c₁ = d ∧ J.hom ≫ j₀ = j₁ ≫ E.hom ∧
      J.hom ≫ pullback.snd β (coefficientModelMap s c j ≫ c₀) ≫ pullback.snd s (j ≫ c) =
        pullback.snd sO (l ≫ cO) ≫ a ∧
      ∀ {Ω : Type} [Field Ω] [IsSepClosed Ω] (x : Spec (.of Ω) ⟶ X₁),
        let y := x ≫ J.hom
        let _ : Nonempty (X₁ : Scheme) := ⟨x (closedPoint Ω)⟩
        let _ : Nonempty (X₀ : Scheme) := ⟨y (closedPoint Ω)⟩
        let _ : IsIntegral X₁ := isIntegral_of_isOpenImmersion j₁
        let _ : IsIntegral X₀ := isIntegral_of_isOpenImmersion j₀
        ∃ A : TopologicalAbelianization (π₁ᵗ(d, j₁, x)) ≃ₜ*
            TopologicalAbelianization (π₁ᵗ(c₁, j₀, y)),
          ∀ v, A (TopologicalAbelianization.mk _ (tameProjection d j₁ x v)) =
            TopologicalAbelianization.mk _
              (tameProjection c₁ j₀ y (fundamentalGroupHom J.hom x v)) := by
  intro b cO l hL a hPull hOpen s sO β c₀ c₁ d X₀ X₁ j₀ j₁
  have hi' : (algebraMap (ResidueField R) (ResidueField O)).comp
      (RingEquiv.refl (ResidueField R)).toRingHom = ResidueField.map i := hi
  have hSq : sO ≫ b = β ≫ s :=
    completedDVR_residueSquare_of_residueMap i (RingEquiv.refl _) hi'
  have hD : IsPullback cO (pullback.fst c b) b c := (IsPullback.of_hasPullback c b).flip
  obtain ⟨E, J, hE, _, _, hJ, hJE, _⟩ :=
    exists_closedMarkedPairIso_of_residueSquare c j b cO (pullback.fst c b)
      hD l a hPull hOpen sO s β hSq
  let : Smooth c := SmoothOfRelativeDimension.smooth 1 c
  let : GeometricallyIntegral c := Smooth.geometricallyIntegral_of_geometricallyConnected c
  let : GeometricallyIntegral c₀ := inferInstanceAs (GeometricallyIntegral (pullback.fst s c))
  let : GeometricallyIntegral cO := inferInstanceAs (GeometricallyIntegral (pullback.snd c b))
  let : IsIntegral (pullback c₀ β) := GeometricallyIntegral.isIntegral_of_subsingleton c₁
  let : IsIntegral (pullback cO sO) := GeometricallyIntegral.isIntegral_of_subsingleton d
  let : IsProper c₁ := inferInstanceAs (IsProper (pullback.snd c₀ β))
  let : IsProper d := inferInstanceAs (IsProper (pullback.snd cO sO))
  let : SmoothOfRelativeDimension 1 c₁ := inferInstanceAs
    (SmoothOfRelativeDimension 1 (pullback.snd c₀ β))
  let : SmoothOfRelativeDimension 1 d := inferInstanceAs
    (SmoothOfRelativeDimension 1 (pullback.snd cO sO))
  let : IsOpenImmersion (coefficientModelMap s c j) :=
    MorphismProperty.of_isPullback (P := @IsOpenImmersion)
      (coefficientBaseChange_isPullback s c j).flip inferInstance
  let : IsOpenImmersion (coefficientModelMap β c₀ (coefficientModelMap s c j)) :=
    MorphismProperty.of_isPullback (P := @IsOpenImmersion)
      (coefficientBaseChange_isPullback β c₀ (coefficientModelMap s c j)).flip inferInstance
  let : IsOpenImmersion (coefficientModelMap sO cO l) :=
    MorphismProperty.of_isPullback (P := @IsOpenImmersion)
      (coefficientBaseChange_isPullback sO cO l).flip inferInstance
  let : IsOpenImmersion j₀ := by dsimp only [j₀]; infer_instance
  let : IsOpenImmersion j₁ := by dsimp only [j₁]; infer_instance
  refine ⟨J, E, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, hE, hJE.symm, hJ, ?_⟩
  intro Ω hField hSep x y hNE₁ hNE₀ hInt₁ hInt₀
  let : IsNoetherian (pullback cO sO : Scheme) := LocallyOfFiniteType.isNoetherian d
  let : IsNoetherian (pullback c₀ β : Scheme) := LocallyOfFiniteType.isNoetherian c₁
  let : TopologicalSpace.NoetherianSpace (X₁ : Scheme) :=
    j₁.isOpenEmbedding.isEmbedding.isInducing.noetherianSpace
  let : TopologicalSpace.NoetherianSpace (X₀ : Scheme) :=
    j₀.isOpenEmbedding.isEmbedding.isInducing.noetherianSpace
  have hqs {Y W : Scheme} (f : Y ⟶ W) [IsOpenImmersion f] : QuasiSeparated f := by
    have : Mono f := IsOpenImmersion.mono f
    have : IsSeparated f := IsSeparated.isSeparated_of_mono f
    exact IsSeparated.instQuasiSeparated f
  have : QuasiSeparated j₁ := hqs j₁
  have : QuasiSeparated j₀ := hqs j₀
  exact exists_tameAbelianizationEquiv_of_smoothProperOpenPairIso d c₁ j₁ j₀ J E hJE.symm
    x y rfl (RingEquiv.refl (ResidueField O))

end AnabelianGeometry.WeightFiltration

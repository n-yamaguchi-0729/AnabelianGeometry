/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.RelativeDivisors.BaseChange.IntegralMarkedPoleBasis
public import Nyll.SchemeTheory.Descent.AffineActionCoordinates
public import Nyll.SchemeTheory.Morphisms.AffineChartPullback
public import Nyll.SchemeTheory.Morphisms.MarkedAffineSectionEvaluation

/-! # Marked evaluation in the actual coefficient tower -/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme.TwoAffineOpenCover AlgebraicCurves.RelativeDivisors

namespace AnabelianGeometry.WeightFiltration

/-- Any section disjoint from the pole lies in the actual positive-pole
complement over the original ring and in every coefficient fibre. -/
theorem markedSectionAfterBaseChange_lies_in_poleComplement
    {R S : Type} [CommRing R] [CommRing S] [Algebra R S] {X : Scheme}
    (c : X ⟶ Spec (.of R)) [IsSeparated c]
    (σ τ : Spec (.of R) ⟶ X) (hσ : σ ≫ c = 𝟙 _) (hτ : τ ≫ c = 𝟙 _)
    (hDisjoint : Disjoint (Set.range τ) (Set.range σ)) (n : ℕ) (hn : n ≠ 0) :
    ⊤ ≤ (markedSectionAfterBaseChange (S := S) c τ hτ) ⁻¹ᵁ
      ((markedSectionAfterBaseChange (S := S) c σ hσ).ker ^ n).supportComplement := by
  have : IsClosedImmersion (σ ≫ c) := by rw [hσ]; infer_instance
  let : IsClosedImmersion σ := IsClosedImmersion.of_comp σ c
  let U := (σ.ker ^ n).supportComplement
  let b := specMap R S
  let π := pullback.fst c b
  let τS := markedSectionAfterBaseChange (S := S) c τ hτ
  have hτπ : τS ≫ π = b ≫ τ := pullback.lift_fst _ _ _
  rw [← markedPoleComplement_preimage (S := S) c σ hσ n]
  intro z _
  change π (τS z) ∈ U
  have hz : π (τS z) = τ (b z) :=
    congrArg (fun f : Spec (.of S) ⟶ X => f z) hτπ
  rw [hz]
  change τ (b z) ∉ ((σ.ker ^ n).support : Set X)
  rw [Scheme.IdealSheafData.support_pow _ n hn, Scheme.Hom.support_ker,
    σ.isClosedEmbedding.isClosed_range.closure_eq]
  exact fun h => Set.disjoint_left.mp hDisjoint ⟨b z, rfl⟩ h

/-- An actual map between two extensions of one curve carries the literal
marked section to the corresponding section over the earlier stage. -/
theorem markedSectionAfterBaseChange_tower_square
    {R S Q : Type} [CommRing R] [CommRing S] [CommRing Q]
    [Algebra R S] [Algebra R Q] [Algebra S Q] [IsScalarTower R S Q]
    {X : Scheme} (c : X ⟶ Spec (.of R)) (τ : Spec (.of R) ⟶ X) (hτ : τ ≫ c = 𝟙 _)
    (φ : pullback c (specMap R Q) ⟶ pullback c (specMap R S))
    (hProj : φ ≫ pullback.fst c (specMap R S) = pullback.fst c (specMap R Q))
    (hBase : φ ≫ pullback.snd c (specMap R S) = pullback.snd c (specMap R Q) ≫ specMap S Q) :
    markedSectionAfterBaseChange (S := Q) c τ hτ ≫ φ =
      specMap S Q ≫ markedSectionAfterBaseChange (S := S) c τ hτ := by
  let τS := markedSectionAfterBaseChange (S := S) c τ hτ
  let τQ := markedSectionAfterBaseChange (S := Q) c τ hτ
  have hSfst : τS ≫ pullback.fst c (specMap R S) = specMap R S ≫ τ := pullback.lift_fst _ _ _
  have hQfst : τQ ≫ pullback.fst c (specMap R Q) = specMap R Q ≫ τ := pullback.lift_fst _ _ _
  have hSsnd : τS ≫ pullback.snd c (specMap R S) = 𝟙 _ := pullback.lift_snd _ _ _
  have hQsnd : τQ ≫ pullback.snd c (specMap R Q) = 𝟙 _ := pullback.lift_snd _ _ _
  change τQ ≫ φ = specMap S Q ≫ τS
  apply pullback.hom_ext
  · rw [Category.assoc, hProj, hQfst, Category.assoc, hSfst,
      ← Category.assoc, Algebra.Descent.specMap_tower R S Q]
  · rw [Category.assoc, hBase, ← Category.assoc, hQsnd, Category.id_comp,
      Category.assoc, hSsnd, Category.comp_id]

/-- Evaluation in a retained marked section commutes with the literal
affine chart algebra homomorphism for the coefficient tower. -/
theorem affineMarkedSectionEvaluation_on_markedPoleTower
    {R S Q : Type} [CommRing R] [CommRing S] [CommRing Q]
    [Algebra R S] [Algebra R Q] [Algebra S Q] [IsScalarTower R S Q]
    {X : Scheme} (c : X ⟶ Spec (.of R)) (τ : Spec (.of R) ⟶ X) (hτ : τ ≫ c = 𝟙 _)
    (φ : pullback c (specMap R Q) ⟶ pullback c (specMap R S))
    (hProj : φ ≫ pullback.fst c (specMap R S) = pullback.fst c (specMap R Q))
    (hBase : φ ≫ pullback.snd c (specMap R S) = pullback.snd c (specMap R Q) ≫ specMap S Q)
    (U : (pullback c (specMap R S)).Opens) (V : (pullback c (specMap R Q)).Opens)
    (hV : V ≤ φ ⁻¹ᵁ U)
    (hUS : ⊤ ≤ (markedSectionAfterBaseChange (S := S) c τ hτ) ⁻¹ᵁ U)
    (hVQ : ⊤ ≤ (markedSectionAfterBaseChange (S := Q) c τ hτ) ⁻¹ᵁ V)
    (z : Γ(pullback c (specMap R S), U)) :
    let cS := pullback.snd c (specMap R S)
    let cQ := pullback.snd c (specMap R Q)
    let τS := markedSectionAfterBaseChange (S := S) c τ hτ
    let τQ := markedSectionAfterBaseChange (S := Q) c τ hτ
    let hS : τS ≫ cS = 𝟙 _ := pullback.lift_snd _ _ _
    let hQ : τQ ≫ cQ = 𝟙 _ := pullback.lift_snd _ _ _
    affineMarkedSectionEvaluation cQ τQ hQ V hVQ
      (affineChartPullbackAlgHom cS cQ φ hBase U V hV z) =
        algebraMap S Q (affineMarkedSectionEvaluation cS τS hS U hUS z) := by
  intro cS cQ τS τQ hS hQ
  exact affineMarkedSectionEvaluation_baseChange cS cQ τS hS τQ hQ φ
    (markedSectionAfterBaseChange_tower_square c τ hτ φ hProj hBase) U V hV hUS hVQ z

end AnabelianGeometry.WeightFiltration

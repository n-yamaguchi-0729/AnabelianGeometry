/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.NormalizedLowChartIntermediateStage
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.LiteralMarkedDeltaActualGeometry
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.OriginalCompletedMarkedCurveGeometry

/-! # The actual markings on normalized scalar charts -/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme.TwoAffineOpenCover AlgebraicCurves.RelativeDivisors
open AlgebraicCurves.Geometry.Schemes.Proofs
open Scheme_TwoAffineOpenCover_exists_stage_baseChangeIsos_structureSheaf
open AlgebraicGeometry.RelPicard.LFP.StageTransport

namespace AnabelianGeometry.WeightFiltration

/-- The marked sections on the scalar extension are pointwise distinct
because their projections to the original model are the original marks. -/
theorem markedSectionAfterBaseChange_pointwise_injective
    {T Q M : Type} [CommRing T] [CommRing Q] [Algebra T Q] {X : Scheme}
    (c : X ⟶ Spec (.of T)) (s : M → (Spec (.of T) ⟶ X)) (hs : ∀ m, s m ≫ c = 𝟙 _)
    (hDistinct : ∀ z : Spec (.of T), Function.Injective (fun m => s m z))
    (z : Spec (.of Q)) :
    Function.Injective (fun m => markedSectionAfterBaseChange (S := Q) c (s m) (hs m) z) := by
  let b := specMap T Q
  let π := pullback.fst c b
  let mQ (m : M) := markedSectionAfterBaseChange (S := Q) c (s m) (hs m)
  have hPoint (m : M) : π (mQ m z) = s m (b z) :=
    congrArg (fun g : Spec (.of Q) ⟶ X => g z) (pullback.lift_fst _ _ _)
  intro m n ht
  apply hDistinct (b z)
  exact (hPoint m).symm.trans ((congrArg (fun w => π w) ht).trans (hPoint n))

/-- The actual positive power of a marked pole has an affine complement at
any scalar extension when the original single-pole complement is affine. -/
theorem markedPoleScalarChart_isAffine
    {T Q : Type} [CommRing T] [CommRing Q] [Algebra T Q] {X : Scheme}
    (c : X ⟶ Spec (.of T)) [IsSeparated c]
    (s : Spec (.of T) ⟶ X) (hs : s ≫ c = 𝟙 _) (n : ℕ) (hn : n ≠ 0)
    (hAffine : IsAffineOpen s.ker.supportComplement) :
    IsAffineOpen (markedPoleIdeal (S := Q) c s hs n).supportComplement := by
  let b := specMap T Q
  let p := pullback.fst c b
  have hb : IsAffineHom b := inferInstanceAs (IsAffineHom (Spec.algebraMap T Q))
  let : IsAffineHom p := MorphismProperty.of_isPullback
    (P := @IsAffineHom) (IsPullback.of_hasPullback c b).flip hb
  have hOpen := markedPoleComplement_preimage (S := Q) c s hs n
  rw [← hOpen]
  change IsAffineOpen (p ⁻¹ᵁ (s.ker ^ n).support.compl)
  rw [Scheme.IdealSheafData.support_pow _ n hn]
  exact hAffine.preimage p

/-- At any field in the coefficient tower the other marks supply actual
points on the normalized chart. -/
theorem markedPoleScalarChart_nonempty
    {T Q M : Type} [CommRing T] [Field Q] [Algebra T Q] {X : Scheme}
    (c : X ⟶ Spec (.of T)) [IsSeparated c]
    (s : M → (Spec (.of T) ⟶ X)) (hs : ∀ m, s m ≫ c = 𝟙 _)
    (m a : M) (hDisjoint : Disjoint (Set.range (s a)) (Set.range (s m)))
    (n : ℕ) (hn : n ≠ 0) :
    Nonempty (markedPoleIdeal (S := Q) c (s m) (hs m) n).supportComplement := by
  let z := IsLocalRing.closedPoint Q
  let t := markedSectionAfterBaseChange (S := Q) c (s a) (hs a)
  let U := (markedPoleIdeal (S := Q) c (s m) (hs m) n).supportComplement
  have hU : ⊤ ≤ t ⁻¹ᵁ U := markedSectionAfterBaseChange_lies_in_poleComplement
    c (s m) (s a) (hs m) (hs a) hDisjoint n hn
  have hz : z ∈ t ⁻¹ᵁ U := hU (show z ∈ (⊤ : (Spec (.of Q)).Opens) from trivial)
  exact ⟨⟨t z, (Scheme.Hom.mem_preimage t).mp hz⟩⟩

end AnabelianGeometry.WeightFiltration

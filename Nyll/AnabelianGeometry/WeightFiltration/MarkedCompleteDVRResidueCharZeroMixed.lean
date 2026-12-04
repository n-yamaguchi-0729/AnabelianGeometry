/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.FirstStageResidueCharZeroComparison
public import Nyll.AnabelianGeometry.WeightFiltration.MixedSpecializationFromGaloisCoverComparison
public import Nyll.EtaleFundamentalGroups.GaloisCovers.SpecializationActualFirstStage
public import Nyll.ProCGroups.Abelian.SigmaMixedBijectiveFromFirstStage

/-! # Mixed specialization of the original punctured curve in residue characteristic zero -/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.FiniteEtale CategoryTheory CategoryTheory.Limits
open CategoryTheory.PreGaloisCategory
open ProCGroups ProCGroups.Abelian ProCGroups.ProC ProCGroups.Abelian.MixedAbelianProSigma

namespace AnabelianGeometry.WeightFiltration

variable {E L : Type} [Field E] [CharZero E] [Field L] [IsAlgClosed L] [Algebra E L]
  (R : ValuationSubring E) [IsDiscreteValuationRing R] [HenselianLocalRing R]
  [HenselianRing R (IsLocalRing.maximalIdeal R)] [IsAdicComplete (IsLocalRing.maximalIdeal R) R]
  [IsAlgClosed (IsLocalRing.ResidueField R)] [Algebra R L] [IsScalarTower R E L]
  [CharZero (IsLocalRing.ResidueField R)]
  {C : Scheme} [IsIntegral C] [IsNormalIntegral C] [IsLocallyNoetherian C]
  (c : C ⟶ Spec (.of R)) [IsProper c] [SmoothOfRelativeDimension 1 c] [GeometricallyConnected c]
  (I : C.IdealSheafData) [IsFiniteEtale (I.subschemeι ≫ c)] [Nonempty I.subscheme]
  (O : C.Opens) [Nonempty O] (hO : (O : Set C) = (I.support : Set C)ᶜ)

local notation "η" => Spec.algebraMap R L
local notation "s" => Spec.map (CommRingCat.ofHom (IsLocalRing.residue R))
variable [ConnectedSpace (Limits.pullback (Spec.algebraMap R L) (O.ι ≫ c) : Scheme)]
  [ConnectedSpace (Limits.pullback (Spec.map (CommRingCat.ofHom (IsLocalRing.residue R)))
      (O.ι ≫ c) : Scheme)]
  {Ω Λ : Type} [Field Ω] [IsSepClosed Ω] [Field Λ] [IsSepClosed Λ]
  (x : Spec (.of Ω) ⟶ Limits.pullback (Spec.algebraMap R L) (O.ι ≫ c))
  (y : Spec (.of Λ) ⟶
    Limits.pullback (Spec.map (CommRingCat.ofHom (IsLocalRing.residue R))) (O.ι ≫ c))

local notation "g" => Limits.pullback.snd η (O.ι ≫ c)
local notation "b" => Limits.pullback.snd s (O.ι ≫ c)

private theorem markedOpen_boundary_nonempty
    {X : Scheme} (O : X.Opens) (I : X.IdealSheafData) [Nonempty I.subscheme]
    (h : (O : Set X) = (I.support : Set X)ᶜ) : ((Set.range O.ι)ᶜ).Nonempty := by
  rw [Scheme.Opens.range_ι, h, compl_compl, ← I.range_subschemeι]
  exact Set.range_nonempty _

include I hO in
/-- On a complete strictly henselian marked model in residue characteristic
zero, both original fibre maps are bijective on mixed quotients. The finite
criterion is obtained through the actual abelian first-stage covers. -/
theorem mixedMap_markedCompleteDVR_fibres_bijective_residueCharZero (sigma : Set ℕ) :
    let mη := MixedAbelianProSigma.map sigma (fundamentalGroupHom g x)
    let mₛ := MixedAbelianProSigma.map sigma (fundamentalGroupHom b y)
    Function.Bijective mη ∧ Function.Bijective mₛ ∧ FiniteSpecializationFactorCriterion mη := by
  intro mη mₛ
  let : IsIntegral (O : Scheme) := isIntegral_of_isOpenImmersion O.ι
  have hboundary := markedOpen_boundary_nonempty O I hO
  have hab := abelianProSigmaMap_markedCompleteDVR_fibres_bijective_residueCharZero
    R c I O hO x y Set.univ
  have hη := fundamentalGroupHom_marked_geometricFibre_surjective_residueCharZero
    (.of R) c I O hO η x
  have hs := fundamentalGroupHom_marked_geometricFibre_surjective_residueCharZero
    (.of R) c I O hO s y
  let hstage (V : FiniteEtale (O : Scheme)) [IsGalois V] :=
    abelianProSigmaMap_galoisOpenCover_fibres_bijective_residueCharZero
      (L := L) R c I O hO hboundary V sigma
  have hMixedη : Function.Bijective mη ∧ FiniteSpecializationFactorCriterion mη :=
    mixedMap_bijective_and_finiteCriterion_of_galois_coverComparison g x sigma hη hab.2.1
      (@fun V hV W a q h z =>
        letI : IsGalois V := hV
        ((hstage V).2 a q h z).injective)
  have hMixedₛ : Function.Bijective mₛ ∧ FiniteSpecializationFactorCriterion mₛ :=
    mixedMap_bijective_and_finiteCriterion_of_galois_coverComparison b y sigma hs hab.1.1
      (@fun V hV W a q h z =>
        letI : IsGalois V := hV
        ((hstage V).1 a q h z).injective)
  exact ⟨hMixedη.1, hMixedₛ.1, hMixedη.2⟩

include I hO in
/-- The mixed specialization through the original marked model identifies
the geometric mixed groups in residue characteristic zero and satisfies
the finite quotient criterion. -/
theorem exists_markedCompleteDVR_mixedSpecialization_residueCharZero
    (t : fiber (x ≫ g) ≅ fiber (y ≫ b)) (sigma : Set ℕ) :
    let mη := MixedAbelianProSigma.map sigma (fundamentalGroupHom g x)
    let mₛ := MixedAbelianProSigma.map sigma (fundamentalGroupHom b y)
    let tMixed := MixedAbelianProSigma.congr sigma (continuousConjAut t)
    ∃ sp : MixedAbelianProSigma.Quotient (G := π₁ᵉᵗ(x)) sigma ≃ₜ*
        MixedAbelianProSigma.Quotient (G := π₁ᵉᵗ(y)) sigma,
      mₛ.comp (ContinuousMonoidHom.toContinuousMonoidHom sp) =
        (ContinuousMonoidHom.toContinuousMonoidHom tMixed).comp mη ∧
      FiniteSpecializationFactorCriterion (ContinuousMonoidHom.toContinuousMonoidHom sp) := by
  intro mη mₛ tMixed
  obtain ⟨hη, hₛ, hc⟩ := mixedMap_markedCompleteDVR_fibres_bijective_residueCharZero
    R c I O hO x y sigma
  exact exists_mixedSpecialization_of_bijective_fibreMaps sigma (fundamentalGroupHom g x)
    (fundamentalGroupHom b y) (continuousConjAut t) hη hₛ hc

end AnabelianGeometry.WeightFiltration

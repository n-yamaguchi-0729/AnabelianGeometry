/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.MarkedCompleteDVRResidueCharZeroMixed
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.BijectiveClosedMixedSpecialization

/-! # The marked mixed specialization at a bijective closed fibre -/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.PreGaloisCategory
open AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open EtaleFundamentalGroups EtaleFundamentalGroups.Tame IsLocalRing
open ProCGroups ProCGroups.Abelian ProCGroups.Abelian.MixedAbelianProSigma

namespace AnabelianGeometry.WeightFiltration

/-- For the actual marked complete model in residue characteristic zero,
the mixed map defined by the fixed relative lift and path is bijective and
has the finite quotient criterion. -/
theorem markedOpen_mixedSpecializationOfBijectiveClosedFibre_finiteCriterion
    {E L : Type} [Field E] [CharZero E] [Field L] [IsAlgClosed L] [Algebra E L]
    (R : ValuationSubring E) [IsDiscreteValuationRing R] [HenselianLocalRing R]
    [HenselianRing R (maximalIdeal R)] [IsAdicComplete (maximalIdeal R) R]
    [IsAlgClosed (ResidueField R)] [Algebra R L] [IsScalarTower R E L] [CharZero (ResidueField R)]
    {C : Scheme} [IsIntegral C] [IsNormalIntegral C] [IsLocallyNoetherian C]
    (c : C ⟶ Spec (.of R)) [IsProper c] [SmoothOfRelativeDimension 1 c]
    [GeometricallyConnected c]
    (I : C.IdealSheafData) [IsFiniteEtale (I.subschemeι ≫ c)] [Nonempty I.subscheme]
    (O : C.Opens) [Nonempty O] (hO : (O : Set C) = (I.support : Set C)ᶜ) :
    let η := Spec.algebraMap R L
    let s := Spec.map (CommRingCat.ofHom (residue R))
    let Wη := pullback η (O.ι ≫ c)
    let Wₛ := pullback s (O.ι ≫ c)
    let a := pullback.snd η (O.ι ≫ c)
    let b := pullback.snd s (O.ι ≫ c)
    ∀ [ConnectedSpace Wη] [ConnectedSpace Wₛ]
      {Ω Λ : Type} [Field Ω] [IsSepClosed Ω] [Field Λ] [IsSepClosed Λ]
      (x : Spec (.of Ω) ⟶ Wη) (y : Spec (.of Λ) ⟶ Wₛ)
      (t : fiber (x ≫ a) ≅ fiber (y ≫ b)) (sigma : Set ℕ),
    let mₛ := MixedAbelianProSigma.map sigma (fundamentalGroupHom b y)
    let α := (ContinuousMonoidHom.toContinuousMonoidHom (continuousConjAut t)).comp
      (fundamentalGroupHom a x)
    ∀ (hClosed : Function.Bijective mₛ)
      {G : Type 1} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
      (Q : π₁ᵉᵗ(y) ≃ₜ* G),
    let sp := mixedSpecializationOfBijectiveClosedFibre sigma α (fundamentalGroupHom b y)
      (ContinuousMonoidHom.toContinuousMonoidHom Q) hClosed
    Function.Bijective sp ∧ FiniteSpecializationFactorCriterion sp := by
  intro η s Wη Wₛ a b hη hₛ Ω Λ hΩ hΩSep hΛ hΛSep x y t sigma mₛ α
    hClosed G hG hTop hGroup hCompact Q sp
  have h := mixedMap_markedCompleteDVR_fibres_bijective_residueCharZero R c I O hO x y sigma
  exact mixedSpecializationOfBijectiveClosedFibre_bijective_and_finiteCriterion
    sigma (fundamentalGroupHom a x) (fundamentalGroupHom b y) Q (continuousConjAut t)
    h.1 hClosed h.2.2

end AnabelianGeometry.WeightFiltration

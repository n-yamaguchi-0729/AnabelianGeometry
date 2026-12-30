/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.LiteralCompletedAbelianSpecializationFibre
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.LiteralCompletedMixedFromAbelianLift
public import Nyll.ProCGroups.Abelian.SigmaMixedMap

/-! # Mixed specialization with the same native relative abelian lifts -/

public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.FiniteEtale AlgebraicCurve CategoryTheory Limits
open CategoryTheory.PreGaloisCategory EtaleFundamentalGroups EtaleFundamentalGroups.Tame
open ProCGroups ProCGroups.Abelian ProCGroups.ProC ProCGroups.Abelian.MixedAbelianProSigma

namespace AnabelianGeometry.WeightFiltration

variable {E L : Type} [Field E] [CharZero E] [Field L] [IsAlgClosed L] [Algebra E L]
  (R : ValuationSubring E) [IsDiscreteValuationRing R] [HenselianLocalRing R]
  [HenselianRing R (IsLocalRing.maximalIdeal R)] [IsAdicComplete (IsLocalRing.maximalIdeal R) R]
  [IsAlgClosed (IsLocalRing.ResidueField R)] [Algebra R L] [IsScalarTower R E L]
  (p : ℕ) [Fact p.Prime] [CharP (IsLocalRing.ResidueField R) p]
  {C : Scheme} [IsIntegral C] [IsNormalIntegral C] [IsLocallyNoetherian C]
  (c : C ⟶ Spec (.of R)) [IsProper c] [SmoothOfRelativeDimension 1 c]
  [GeometricallyConnected c]
  (I : C.IdealSheafData) [IsFiniteEtale (I.subschemeι ≫ c)] [Nonempty I.subscheme]
  (O : C.Opens) [Nonempty O] (hO : (O : Set C) = (I.support : Set C)ᶜ)

local notation "k" => IsLocalRing.ResidueField R
local notation "η" => Spec.algebraMap R L
local notation "s" => Spec.map (CommRingCat.ofHom (IsLocalRing.residue R))
local notation "Xη" => Limits.pullback η (O.ι ≫ c)
local notation "Xₛ" => Limits.pullback s (O.ι ≫ c)
local notation "g" => Limits.pullback.snd η (O.ι ≫ c)
local notation "b" => Limits.pullback.snd s (O.ι ≫ c)

include I hO in
/-- The mixed specialization of the literal closed fibre uses the very same
relative abelian and proper primary lifts as the full abelian specialization. -/
theorem exists_completedDVR_mixedAndAbelianSpecialization_of_literal_closed_fibre
    [ConnectedSpace (Limits.pullback (Spec.algebraMap R L) (O.ι ≫ c) : Scheme)]
    {Ω Λ : Type} [Field Ω] [IsSepClosed Ω] [Field Λ] [IsSepClosed Λ]
    (x : Spec (.of Ω) ⟶ Xη) (y : Spec (.of Λ) ⟶ Xₛ)
    (t : fiber (x ≫ g) ≅ fiber (y ≫ b)) (sigma : Set ℕ) (hpSigma : p ∉ sigma) :
    let Z := Limits.pullback c s
    let d := Limits.pullback.snd c s
    let j := coefficientModelMap s c O.ι ≫ (pullbackSymmetry s c).hom
    ∃ (_ : IsIntegral Z) (_ : IsIntegral Xₛ) (_ : SmoothOfRelativeDimension 1 d)
      (_ : IsOpenImmersion j),
    let G := π₁ᵗ(d, j, y)
    let q := tameProjection d j y
    let α := (ContinuousMonoidHom.ofClass (continuousConjAut t)).comp
      (fundamentalGroupHom g x)
    let m := MixedAbelianProSigma.mk (G := G) sigma
    let mη := MixedAbelianProSigma.mk (G := π₁ᵉᵗ(x)) sigma
    ∃ (r : π₁ᵉᵗ(y ≫ b) →ₜ* TopologicalAbelianization G)
      (rₚ : π₁ᵉᵗ((y ≫ b) ≫ O.ι) →ₜ* AbelianProPQuotient p G)
      (u : π₁ᵉᵗ(y ≫ b) →ₜ* MixedAbelianProSigma.Quotient (G := G) sigma)
      (sp : MixedAbelianProSigma.Quotient (G := π₁ᵉᵗ(x)) sigma →ₜ*
        MixedAbelianProSigma.Quotient (G := G) sigma),
      let f := TopologicalAbelianization.lift (r.comp α)
      (∀ v, r (fundamentalGroupHom b y v) = TopologicalAbelianization.mk G (q v)) ∧
      (∀ v, (primaryQuotientPair p _ (r v)).1 = rₚ (fundamentalGroupHom O.ι (y ≫ b) v)) ∧
      u.comp (fundamentalGroupHom b y) = m.comp q ∧ sp.comp mη = u.comp α ∧
      Function.Surjective sp ∧ FiniteSpecializationFactorCriterion sp ∧
      (TopologicalAbelianization.mkₜ _).comp u = (TopologicalAbelianization.map m).comp r ∧
      (TopologicalAbelianization.map sp).comp (TopologicalAbelianization.map mη) =
        (TopologicalAbelianization.map m).comp f ∧
      Function.Surjective f ∧ HasOpenNormalBasisInClass (FiniteGroupClass.pGroup p) f.ker ∧
      ∀ u' : π₁ᵉᵗ(y ≫ b) →ₜ* MixedAbelianProSigma.Quotient (G := G) sigma,
        (u'.comp (fundamentalGroupHom b y) = m.comp q ∧ (TopologicalAbelianization.mkₜ _).comp u' =
          (TopologicalAbelianization.map m).comp r) → u' = u := by
  intro Z d j
  have hAbelian :=
    exists_completedDVR_abelianSpecialization_of_literal_closed_fibre R p c I O hO x y t
  obtain ⟨hZ, hClosed, hd, hj, r, rp, hr, hPrimary, hf, hker⟩ := hAbelian
  let : IsIntegral Z := hZ
  let : IsIntegral Xₛ := hClosed
  let : SmoothOfRelativeDimension 1 d := hd
  let : IsOpenImmersion j := hj
  have hMixed := exists_completedDVR_mixedSpecialization_of_relativeAbelianLift R p c I O hO x y
    d j t sigma hpSigma r rp hr hPrimary
  obtain ⟨u, sp, hu, hsp, hSurj, hCrit, hAb, hSquare, hUnique⟩ := hMixed
  exact ⟨hZ, hClosed, hd, hj, r, rp, u, sp, hr, hPrimary, hu, hsp,
    hSurj, hCrit, hAb, hSquare, hf, hker, hUnique⟩

end AnabelianGeometry.WeightFiltration

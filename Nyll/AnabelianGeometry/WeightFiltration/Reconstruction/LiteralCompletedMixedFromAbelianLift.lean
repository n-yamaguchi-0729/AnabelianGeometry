/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.GenericMixedFiniteSpecializationCriterion
public import Nyll.EtaleFundamentalGroups.Inertia.Tame.BoundaryWildProSigmaImage
public import Nyll.EtaleFundamentalGroups.Kummer.AdjoinRoot.FiniteAbelianQuotientCompactification

/-! # Mixed specialization from the actual completed abelian lift -/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.FiniteEtale CategoryTheory CategoryTheory.Limits
open CategoryTheory.PreGaloisCategory EtaleFundamentalGroups.Tame EtaleFundamentalGroups.Kummer
open ProCGroups ProCGroups.ProC ProCGroups.Abelian ProCGroups.Abelian.MixedAbelianProSigma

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
local notation "g" => Limits.pullback.snd η (O.ι ≫ c)
local notation "b" => Limits.pullback.snd s (O.ι ≫ c)

variable [ConnectedSpace (Limits.pullback (Spec.algebraMap R L) (O.ι ≫ c) : Scheme)]
  [IsIntegral (Limits.pullback (Spec.map (CommRingCat.ofHom (IsLocalRing.residue R)))
    (O.ι ≫ c) : Scheme)]
  {Ω Λ : Type} [Field Ω] [IsSepClosed Ω] [Field Λ] [IsSepClosed Λ]
  (x : Spec (.of Ω) ⟶ Limits.pullback (Spec.algebraMap R L) (O.ι ≫ c))
  (y : Spec (.of Λ) ⟶ Limits.pullback (Spec.map (CommRingCat.ofHom (IsLocalRing.residue R)))
    (O.ι ≫ c))

include I hO in
/-- The supplied native abelian and proper primary lifts define the actual
first-stage covers and the mixed specialization. Both abelian squares
retain the original lifts, including the one on the geometric fibres. -/
theorem exists_completedDVR_mixedSpecialization_of_relativeAbelianLift
    {Z : Scheme} [IsIntegral Z] (d : Z ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 d]
    (j : Limits.pullback s (O.ι ≫ c) ⟶ Z) [IsOpenImmersion j]
    (t : fiber (x ≫ g) ≅ fiber (y ≫ b)) (sigma : Set ℕ) (hpSigma : p ∉ sigma) :
    let G := π₁ᵗ(d, j, y)
    let q := tameProjection d j y
    let a := fundamentalGroupHom b y
    let α := (ContinuousMonoidHom.toContinuousMonoidHom (continuousConjAut t)).comp
      (fundamentalGroupHom g x)
    let Δ := MixedAbelianProSigma.Quotient (G := G) sigma
    let m : G →ₜ* Δ := ⟨QuotientGroup.mk' (MixedAbelianProSigma.kernel sigma G),
      QuotientGroup.continuous_mk⟩
    let mη : π₁ᵉᵗ(x) →ₜ* MixedAbelianProSigma.Quotient (G := π₁ᵉᵗ(x)) sigma :=
      ⟨QuotientGroup.mk' (MixedAbelianProSigma.kernel sigma _), QuotientGroup.continuous_mk⟩
    ∀ (r : π₁ᵉᵗ(y ≫ b) →ₜ* TopologicalAbelianization G)
      (rₚ : π₁ᵉᵗ((y ≫ b) ≫ O.ι) →ₜ* AbelianProPQuotient p G),
      (∀ v, r (a v) = TopologicalAbelianization.mk G (q v)) →
      (∀ v, (primaryQuotientPair p _ (r v)).1 = rₚ (fundamentalGroupHom O.ι (y ≫ b) v)) →
    ∃ (u : π₁ᵉᵗ(y ≫ b) →ₜ* Δ)
      (sp : MixedAbelianProSigma.Quotient (G := π₁ᵉᵗ(x)) sigma →ₜ* Δ),
      u.comp a = m.comp q ∧ sp.comp mη = u.comp α ∧ Function.Surjective sp ∧
      FiniteSpecializationFactorCriterion sp ∧
      (TopologicalAbelianization.mkₜ Δ).comp u = (TopologicalAbelianization.map m).comp r ∧
      (TopologicalAbelianization.map sp).comp (TopologicalAbelianization.map mη) =
        (TopologicalAbelianization.map m).comp (TopologicalAbelianization.lift (r.comp α)) ∧
      ∀ u' : π₁ᵉᵗ(y ≫ b) →ₜ* Δ,
        (u'.comp a = m.comp q ∧
          (TopologicalAbelianization.mkₜ Δ).comp u' = (TopologicalAbelianization.map m).comp r) →
        u' = u := by
  intro G q a α Δ m mη r rₚ hr hp
  have hbd : ((Set.range O.ι)ᶜ).Nonempty := by
    rw [Scheme.Opens.range_ι, hO, compl_compl, ← I.range_subschemeι]
    exact Set.range_nonempty _
  have hq : Function.Surjective q := tameProjection_surjective d j y
  have hC : HasSmoothProperQuotientCompactifications c O (y ≫ b) r := by
    intro A hGroup hTop hTopGrp hFin hDisc z hz
    have hsurj : Function.Surjective (z.comp r) := by
      intro v
      obtain ⟨w, rfl⟩ := hz v
      obtain ⟨β, rfl⟩ := TopologicalAbelianization.surjective_mk G w
      obtain ⟨γ, rfl⟩ := hq β
      exact ⟨a γ, congrArg z (hr γ)⟩
    exact exists_finiteAbelianQuotient_smoothProper_markedCompactification
      (.of R) p C c I O hO (y ≫ b) r z hsurj rₚ hp
  have hWild (Q : Type 1) [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
      [Finite Q] [DiscreteTopology Q] (z : π₁ᵉᵗ(y) →ₜ* Q)
      (hQ : FiniteGroupClass.sigmaGroup sigma (Subgroup.closedCommutator Q))
      (hz : q.ker ≤ (Subgroup.closedCommutator Q).comap z.toMonoidHom) : q.ker ≤ z.ker := by
    let D := Subgroup.closedCommutator Q
    have hD : HasOpenNormalBasisInClass (FiniteGroupClass.sigmaGroup sigma) D :=
      HasOpenNormalBasisInClass.of_finite_discrete
        (FiniteGroupClass.sigmaGroup_quotientClosed sigma) hQ
    exact tameProjection_ker_le_of_proSigma_image d j p hpSigma D hD y z hz
  let : Smooth c := SmoothOfRelativeDimension.smooth 1 c
  let : GeometricallyIntegral c := Smooth.geometricallyIntegral_of_geometricallyConnected c
  obtain ⟨u, sp, hU, hSp, hSurj, hAbRel, hUnique⟩ :=
    exists_genericMixedSpecialization_of_compactifications_with_abelianization
      R p c I O hO x y t hbd q hq sigma hpSigma r rₚ hr hp hC
  have hCrit := finiteSpecializationFactorCriterion_of_relativeLift
    R p c O x y t hbd q hq sigma hpSigma hWild r rₚ hr hp hC u sp hU hSp hSurj hAbRel
  exact ⟨u, sp, hU, hSp, hSurj, hCrit, hAbRel,
    abelianizationMap_specialization_comp mη m α u sp hSp r hAbRel, hUnique⟩

end AnabelianGeometry.WeightFiltration

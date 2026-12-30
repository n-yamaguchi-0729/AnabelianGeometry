/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.GenericMixedSpecializationFromCompactifications
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.SpecializationKernelFormula
public import Nyll.ProCGroups.Abelian.SigmaMixedSpecializationCriterion
public import Nyll.ProCGroups.Abelian.SigmaMixedSpecializationAbelianization

/-! # The finite quotient criterion for the mixed specialization -/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.FiniteEtale CategoryTheory Limits
open CategoryTheory.PreGaloisCategory
open ProCGroups ProCGroups.Abelian ProCGroups.ProC MixedAbelianProSigma

namespace AnabelianGeometry.WeightFiltration

variable {E L : Type} [Field E] [CharZero E] [Field L] [IsAlgClosed L] [Algebra E L]
  (R : ValuationSubring E) [IsDiscreteValuationRing R] [HenselianLocalRing R]
  [HenselianRing R (IsLocalRing.maximalIdeal R)] [IsAdicComplete (IsLocalRing.maximalIdeal R) R]
  [IsAlgClosed (IsLocalRing.ResidueField R)] [Algebra R L] [IsScalarTower R E L]
  (p : ℕ) [Fact p.Prime] [CharP (IsLocalRing.ResidueField R) p]
  {C : Scheme} [IsIntegral C] [IsNormalIntegral C] [IsLocallyNoetherian C]
  (c : C ⟶ Spec (.of R)) [IsProper c] [SmoothOfRelativeDimension 1 c]
  [GeometricallyIntegral c] [GeometricallyConnected c]
  (I : C.IdealSheafData) [IsFiniteEtale (I.subschemeι ≫ c)] [Nonempty I.subscheme]
  (O : C.Opens) [Nonempty O] (hO : (O : Set C) = (I.support : Set C)ᶜ)

local notation "η" => Spec.algebraMap R L
local notation "s" => Spec.map (CommRingCat.ofHom (IsLocalRing.residue R))
variable [ConnectedSpace (Limits.pullback (Spec.algebraMap R L) (O.ι ≫ c) : Scheme)]
  {Ω : Type} [Field Ω] [IsSepClosed Ω]
  (x : Spec (.of Ω) ⟶ Limits.pullback (Spec.algebraMap R L) (O.ι ≫ c))

local notation "g" => Limits.pullback.snd η (O.ι ≫ c)

omit [IsNormalIntegral C] [IsLocallyNoetherian C] [IsProper c] [SmoothOfRelativeDimension 1 c]
  [GeometricallyIntegral c] [GeometricallyConnected c]
  [IsFiniteEtale (I.subschemeι ≫ c)] [Nonempty I.subscheme] in
/-- The finite factor criterion for the specified relative lift and its
generic mixed map, retaining both original specialization maps. -/
theorem finiteSpecializationFactorCriterion_of_relativeLift
    [ConnectedSpace (pullback (Spec.map (CommRingCat.ofHom (IsLocalRing.residue R)))
      (O.ι ≫ c) : Scheme)]
    {Λ : Type} [Field Λ] [IsSepClosed Λ] (y : Spec (.of Λ) ⟶ pullback s (O.ι ≫ c))
    (t : fiber (x ≫ g) ≅ fiber (y ≫ pullback.snd s (O.ι ≫ c)))
    (hbd : ((Set.range O.ι)ᶜ).Nonempty)
    {G : Type 1} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
    (q : π₁ᵉᵗ(y) →ₜ* G) (hq : Function.Surjective q)
    (sigma : Set ℕ) (hpSigma : p ∉ sigma)
    (hWild : ∀ (Q : Type 1) [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
      [Finite Q] [DiscreteTopology Q] (z : π₁ᵉᵗ(y) →ₜ* Q),
      FiniteGroupClass.sigmaGroup sigma (Subgroup.closedCommutator Q) →
      q.ker ≤ (Subgroup.closedCommutator Q).comap z.toMonoidHom → q.ker ≤ z.ker) :
    let b := pullback.snd s (O.ι ≫ c)
    let Δ := Quotient (G := G) sigma
    let m₀ : G →ₜ* Δ := ⟨QuotientGroup.mk' (kernel sigma G), QuotientGroup.continuous_mk⟩
    let a := fundamentalGroupHom b y
    let α := (ContinuousMonoidHom.ofClass (continuousConjAut t)).comp
      (fundamentalGroupHom g x)
    let Δη := Quotient (G := Aut (fiber x)) sigma
    let mη : Aut (fiber x) →ₜ* Δη :=
      ⟨QuotientGroup.mk' (kernel sigma _), QuotientGroup.continuous_mk⟩
    ∀ (r : π₁ᵉᵗ(y ≫ b) →ₜ* TopologicalAbelianization G)
      (rₚ : π₁ᵉᵗ((y ≫ b) ≫ O.ι) →ₜ* AbelianProPQuotient p G),
      (∀ v, r (a v) = TopologicalAbelianization.mk G (q v)) →
      (∀ v, (primaryQuotientPair p (TopologicalAbelianization G) (r v)).1 =
        rₚ (fundamentalGroupHom O.ι (y ≫ b) v)) →
      HasSmoothProperQuotientCompactifications c O (y ≫ b) r →
      ∀ (u : π₁ᵉᵗ(y ≫ b) →ₜ* Δ) (sp : Δη →ₜ* Δ),
        u.comp a = m₀.comp q → sp.comp mη = u.comp α → Function.Surjective sp →
        (TopologicalAbelianization.mkₜ Δ).comp u = (TopologicalAbelianization.map m₀).comp r →
        FiniteSpecializationFactorCriterion sp := by
  intro b Δ m₀ a α Δη mη r rₚ hr hp hC u sp hu hsp hs hAb
  let : TotallyDisconnectedSpace Δη :=
    totallyDisconnectedSpace_quotient_closedNormal (kernel sigma _) (kernel_isClosed sigma)
  let : TotallyDisconnectedSpace Δ :=
    totallyDisconnectedSpace_quotient_closedNormal (kernel sigma G) (kernel_isClosed sigma)
  have hcrit : FiniteSpecializationFactorCriterion sp := by
    unfold FiniteSpecializationFactorCriterion
    intro Q hGroup hTop hTopGrp hFin hDisc f hf
    constructor
    · rintro ⟨v, hv⟩
      rw [← hv, TopologicalAbelianization.map_comp]
      intro z hz
      change TopologicalAbelianization.map v (TopologicalAbelianization.map sp z) = 1
      rw [show TopologicalAbelianization.map sp z = 1 from hz, map_one]
    · intro hk
      refine exists_finite_factor_mixedSpecialization sigma a q hq α r hr u sp hs f hf hk
        (hWild Q) hsp hu hAb ?_ ?_
      · intro v hv z hz hSurj
        have : Nonempty (pullback s (O.ι ≫ c) : Scheme) := ConnectedSpace.toNonempty
        exact abelianProSigmaMap_genericFirstStage_bijective
          R p c O hbd x (y ≫ b) t r hC v hv z sigma hpSigma hz hSurj
      · intro v hv z hz hSurj
        have : Nonempty (pullback η (O.ι ≫ c) : Scheme) := ConnectedSpace.toNonempty
        exact abelianProSigmaMap_closedFirstStage_bijective
          (L := L) R p c O hbd y r hC v hv z sigma hpSigma hz hSurj
  exact hcrit

include I hO in
/-- The finite quotient criterion and kernel formula follow for
the original relative lifts when the closed restriction kills wild inertia. -/
theorem exists_genericMixedSpecialization_with_finiteCriterion_and_abelianization
    [ConnectedSpace (pullback (Spec.map (CommRingCat.ofHom (IsLocalRing.residue R)))
      (O.ι ≫ c) : Scheme)]
    {Λ : Type} [Field Λ] [IsSepClosed Λ] (y : Spec (.of Λ) ⟶ pullback s (O.ι ≫ c))
    (t : fiber (x ≫ g) ≅ fiber (y ≫ pullback.snd s (O.ι ≫ c)))
    (hbd : ((Set.range O.ι)ᶜ).Nonempty)
    {G : Type 1} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
    (q : π₁ᵉᵗ(y) →ₜ* G) (hq : Function.Surjective q)
    (sigma : Set ℕ) (hpSigma : p ∉ sigma)
    (hWild : ∀ (Q : Type 1) [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
      [Finite Q] [DiscreteTopology Q] (z : π₁ᵉᵗ(y) →ₜ* Q),
      FiniteGroupClass.sigmaGroup sigma (Subgroup.closedCommutator Q) →
      q.ker ≤ (Subgroup.closedCommutator Q).comap z.toMonoidHom → q.ker ≤ z.ker) :
    let b := pullback.snd s (O.ι ≫ c)
    let Δ := Quotient (G := G) sigma
    let m₀ : G →ₜ* Δ := ⟨QuotientGroup.mk' (kernel sigma G), QuotientGroup.continuous_mk⟩
    let a := fundamentalGroupHom b y
    let α := (ContinuousMonoidHom.ofClass (continuousConjAut t)).comp
      (fundamentalGroupHom g x)
    let Δη := Quotient (G := Aut (fiber x)) sigma
    let mη : Aut (fiber x) →ₜ* Δη :=
      ⟨QuotientGroup.mk' (kernel sigma _), QuotientGroup.continuous_mk⟩
    ∀ (r : π₁ᵉᵗ(y ≫ b) →ₜ* TopologicalAbelianization G)
      (rₚ : π₁ᵉᵗ((y ≫ b) ≫ O.ι) →ₜ* AbelianProPQuotient p G),
      (∀ v, r (a v) = TopologicalAbelianization.mk G (q v)) →
      (∀ v, (primaryQuotientPair p (TopologicalAbelianization G) (r v)).1 =
        rₚ (fundamentalGroupHom O.ι (y ≫ b) v)) →
      HasSmoothProperQuotientCompactifications c O (y ≫ b) r →
      ∃ (u : π₁ᵉᵗ(y ≫ b) →ₜ* Δ) (sp : Δη →ₜ* Δ),
        u.comp a = m₀.comp q ∧ sp.comp mη = u.comp α ∧ Function.Surjective sp ∧
          (TopologicalAbelianization.map sp).comp (TopologicalAbelianization.map mη) =
            (TopologicalAbelianization.map m₀).comp (TopologicalAbelianization.lift (r.comp α)) ∧
          FiniteSpecializationFactorCriterion sp ∧
          sp.ker = sInf {N : Subgroup Δη | ∃ U : OpenNormalSubgroup Δη, (U : Subgroup Δη) = N ∧
            (TopologicalAbelianization.map sp).ker ≤
              (TopologicalAbelianization.map U.quotientProj).ker} := by
  intro b Δ m₀ a α Δη mη r rₚ hr hp hC
  obtain ⟨u, sp, hu, hsp, hs, hAb, _⟩ :=
    exists_genericMixedSpecialization_of_compactifications_with_abelianization
      R p c I O hO x y t hbd q hq sigma hpSigma r rₚ hr hp hC
  have hcrit := finiteSpecializationFactorCriterion_of_relativeLift
    R p c O x y t hbd q hq sigma hpSigma hWild r rₚ hr hp hC u sp hu hsp hs hAb
  let _ : TotallyDisconnectedSpace Δη :=
    totallyDisconnectedSpace_quotient_closedNormal (kernel sigma _) (kernel_isClosed sigma)
  let _ : TotallyDisconnectedSpace Δ :=
    totallyDisconnectedSpace_quotient_closedNormal (kernel sigma G) (kernel_isClosed sigma)
  have hAbSp := abelianizationMap_specialization_comp mη m₀ α u sp hsp r hAb
  refine ⟨u, sp, hu, hsp, hs, hAbSp, hcrit, ker_eq_sInf_openNormal_over_abelianization sp hs ?_⟩
  intro U hU z hz
  unfold FiniteSpecializationFactorCriterion at hcrit
  obtain ⟨v, hv⟩ :=
    (hcrit (Δη ⧸ (U : Subgroup Δη)) U.quotientProj U.quotientProj_surjective).2 hU
  apply OpenNormalSubgroup.quotientProj_eq_one_iff.mp
  have hvz := DFunLike.congr_fun hv z
  change v (sp z) = U.quotientProj z at hvz
  rw [show sp z = 1 from hz, map_one] at hvz
  exact hvz.symm

include I hO in
/-- The finite quotient criterion and kernel formula follow for
the original relative lifts when the closed restriction kills wild inertia. -/
theorem exists_genericMixedSpecialization_with_finiteCriterion
    [ConnectedSpace (pullback (Spec.map (CommRingCat.ofHom (IsLocalRing.residue R)))
      (O.ι ≫ c) : Scheme)]
    {Λ : Type} [Field Λ] [IsSepClosed Λ] (y : Spec (.of Λ) ⟶ pullback s (O.ι ≫ c))
    (t : fiber (x ≫ g) ≅ fiber (y ≫ pullback.snd s (O.ι ≫ c)))
    (hbd : ((Set.range O.ι)ᶜ).Nonempty)
    {G : Type 1} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
    (q : π₁ᵉᵗ(y) →ₜ* G) (hq : Function.Surjective q)
    (sigma : Set ℕ) (hpSigma : p ∉ sigma)
    (hWild : ∀ (Q : Type 1) [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
      [Finite Q] [DiscreteTopology Q] (z : π₁ᵉᵗ(y) →ₜ* Q),
      FiniteGroupClass.sigmaGroup sigma (Subgroup.closedCommutator Q) →
      q.ker ≤ (Subgroup.closedCommutator Q).comap z.toMonoidHom → q.ker ≤ z.ker) :
    let b := pullback.snd s (O.ι ≫ c)
    let Δ := Quotient (G := G) sigma
    let m₀ : G →ₜ* Δ := ⟨QuotientGroup.mk' (kernel sigma G), QuotientGroup.continuous_mk⟩
    let a := fundamentalGroupHom b y
    let α := (ContinuousMonoidHom.ofClass (continuousConjAut t)).comp
      (fundamentalGroupHom g x)
    let Δη := Quotient (G := Aut (fiber x)) sigma
    let mη : Aut (fiber x) →ₜ* Δη :=
      ⟨QuotientGroup.mk' (kernel sigma _), QuotientGroup.continuous_mk⟩
    ∀ (r : π₁ᵉᵗ(y ≫ b) →ₜ* TopologicalAbelianization G)
      (rₚ : π₁ᵉᵗ((y ≫ b) ≫ O.ι) →ₜ* AbelianProPQuotient p G),
      (∀ v, r (a v) = TopologicalAbelianization.mk G (q v)) →
      (∀ v, (primaryQuotientPair p (TopologicalAbelianization G) (r v)).1 =
        rₚ (fundamentalGroupHom O.ι (y ≫ b) v)) →
      HasSmoothProperQuotientCompactifications c O (y ≫ b) r →
      ∃ (u : π₁ᵉᵗ(y ≫ b) →ₜ* Δ) (sp : Δη →ₜ* Δ),
        u.comp a = m₀.comp q ∧ sp.comp mη = u.comp α ∧ Function.Surjective sp ∧
          FiniteSpecializationFactorCriterion sp ∧
          sp.ker = sInf {N : Subgroup Δη | ∃ U : OpenNormalSubgroup Δη, (U : Subgroup Δη) = N ∧
            (TopologicalAbelianization.map sp).ker ≤
              (TopologicalAbelianization.map U.quotientProj).ker} := by
  intro b Δ m₀ a α Δη mη r rₚ hr hp hC
  obtain ⟨u, sp, hu, hsp, hs, _, hcrit, hker⟩ :=
    exists_genericMixedSpecialization_with_finiteCriterion_and_abelianization
      R p c I O hO x y t hbd q hq sigma hpSigma hWild r rₚ hr hp hC
  exact ⟨u, sp, hu, hsp, hs, hcrit, hker⟩

end AnabelianGeometry.WeightFiltration

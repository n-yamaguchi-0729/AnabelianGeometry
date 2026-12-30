/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.MarkedCompleteDVRRelativeTameMixedCompactifications
public import Nyll.AnabelianGeometry.WeightFiltration.GenericAbelianFromRelativeLift
public import Nyll.AnabelianGeometry.WeightFiltration.MarkedCompleteDVRFirstStagePrimaryFactor
public import Nyll.AnabelianGeometry.WeightFiltration.GenericMixedFromRelativeLift
public import Nyll.ProCGroups.Abelian.SigmaMixedFunctoriality

/-! # Mixed specialization from the specified compactifications -/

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

include I hO in
/-- The actual compactifications and the primary factor of the same
relative abelian lift give the mixed specialization on the two fibres. -/
theorem exists_genericMixedSpecialization_of_compactifications_with_abelianization
    [ConnectedSpace (pullback (Spec.map (CommRingCat.ofHom (IsLocalRing.residue R)))
      (O.ι ≫ c) : Scheme)]
    {Λ : Type} [Field Λ] [IsSepClosed Λ] (y : Spec (.of Λ) ⟶ pullback s (O.ι ≫ c))
    (t : fiber (x ≫ g) ≅ fiber (y ≫ pullback.snd s (O.ι ≫ c)))
    (hbd : ((Set.range O.ι)ᶜ).Nonempty)
    {G : Type 1} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
    (q : π₁ᵉᵗ(y) →ₜ* G) (hq : Function.Surjective q)
    (sigma : Set ℕ) (hpSigma : p ∉ sigma) :
    let b := pullback.snd s (O.ι ≫ c)
    let Δ := Quotient (G := G) sigma
    let m₀ : G →ₜ* Δ := ⟨QuotientGroup.mk' (kernel sigma G), QuotientGroup.continuous_mk⟩
    let a := fundamentalGroupHom b y
    let α := (ContinuousMonoidHom.ofClass (continuousConjAut t)).comp
      (fundamentalGroupHom g x)
    let mη : Aut (fiber x) →ₜ* Quotient (G := Aut (fiber x)) sigma :=
      ⟨QuotientGroup.mk' (kernel sigma _), QuotientGroup.continuous_mk⟩
    ∀ (r : π₁ᵉᵗ(y ≫ b) →ₜ* TopologicalAbelianization G)
      (rₚ : π₁ᵉᵗ((y ≫ b) ≫ O.ι) →ₜ* AbelianProPQuotient p G),
      (∀ v, r (a v) = TopologicalAbelianization.mk G (q v)) →
      (∀ v, (primaryQuotientPair p (TopologicalAbelianization G) (r v)).1 =
        rₚ (fundamentalGroupHom O.ι (y ≫ b) v)) →
      HasSmoothProperQuotientCompactifications c O (y ≫ b) r →
      ∃ (u : π₁ᵉᵗ(y ≫ b) →ₜ* Δ) (sp : Quotient (G := Aut (fiber x)) sigma →ₜ* Δ),
        u.comp a = m₀.comp q ∧ sp.comp mη = u.comp α ∧ Function.Surjective sp ∧
          (TopologicalAbelianization.mkₜ _).comp u = (TopologicalAbelianization.map m₀).comp r ∧
          (∀ u' : π₁ᵉᵗ(y ≫ b) →ₜ* Δ,
            (u'.comp a = m₀.comp q ∧
              (TopologicalAbelianization.mkₜ _).comp u' =
                (TopologicalAbelianization.map m₀).comp r) → u' = u) := by
  intro b Δ m₀ a α mη r rₚ hr hp hC
  let : TotallyDisconnectedSpace (TopologicalAbelianization G) :=
    totallyDisconnectedSpace_quotient_closedNormal (Subgroup.closedCommutator G)
      (Subgroup.isClosed_closedCommutator G)
  have hm : Function.Surjective m₀ := QuotientGroup.mk'_surjective (kernel sigma G)
  have : Nonempty (pullback (Spec.algebraMap R L) (O.ι ≫ c) : Scheme) :=
    ConnectedSpace.toNonempty
  obtain ⟨u, ⟨hu, hAb⟩, hUnique⟩ :=
    existsUnique_relativeTameMixedLift_of_compactifications
      (L := L) R p c O hbd y sigma hpSigma q hq r hr hC
  have hu' : Function.Surjective u :=
    Function.Surjective.of_comp (hu.symm ▸ hm.comp hq : Function.Surjective (u.comp a))
  have hr' : Function.Surjective r := by
    intro d
    obtain ⟨v, hv⟩ := TopologicalAbelianization.surjective_mk G d
    obtain ⟨z, hz⟩ := hq v
    exact ⟨a z, (hr z).trans ((congrArg (TopologicalAbelianization.mk G) hz).trans hv)⟩
  have hη : Function.Surjective (r.comp α) :=
    surjective_generic_relativeAbelianLift R p c I O hO x y t r rₚ hp hr'
  have : Nonempty (pullback s (O.ι ≫ c) : Scheme) := ConnectedSpace.toNonempty
  have hSurj : Function.Surjective (u.comp α) :=
    surjective_generic_mixedLift_of_compactifications (L := L)
      R p c O hbd x (y ≫ b) t r hC sigma hpSigma u hu' hη hAb
  obtain ⟨sp, hsp, _⟩ := existsUnique_factor_to_mixedQuotient sigma (u.comp α)
  have hsp' : Function.Surjective (sp.comp mη) := by
    rw [hsp]
    exact hSurj
  exact ⟨u, sp, hu, hsp, Function.Surjective.of_comp hsp', hAb, hUnique⟩

include I hO in
/-- The actual compactifications and the primary factor of the same
relative abelian lift give the mixed specialization on the two fibres. -/
theorem exists_genericMixedSpecialization_of_compactifications
    [ConnectedSpace (pullback (Spec.map (CommRingCat.ofHom (IsLocalRing.residue R)))
      (O.ι ≫ c) : Scheme)]
    {Λ : Type} [Field Λ] [IsSepClosed Λ] (y : Spec (.of Λ) ⟶ pullback s (O.ι ≫ c))
    (t : fiber (x ≫ g) ≅ fiber (y ≫ pullback.snd s (O.ι ≫ c)))
    (hbd : ((Set.range O.ι)ᶜ).Nonempty)
    {G : Type 1} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
    (q : π₁ᵉᵗ(y) →ₜ* G) (hq : Function.Surjective q)
    (sigma : Set ℕ) (hpSigma : p ∉ sigma) :
    let b := pullback.snd s (O.ι ≫ c)
    let Δ := Quotient (G := G) sigma
    let m₀ : G →ₜ* Δ := ⟨QuotientGroup.mk' (kernel sigma G), QuotientGroup.continuous_mk⟩
    let a := fundamentalGroupHom b y
    let α := (ContinuousMonoidHom.ofClass (continuousConjAut t)).comp
      (fundamentalGroupHom g x)
    let mη : Aut (fiber x) →ₜ* Quotient (G := Aut (fiber x)) sigma :=
      ⟨QuotientGroup.mk' (kernel sigma _), QuotientGroup.continuous_mk⟩
    ∀ (r : π₁ᵉᵗ(y ≫ b) →ₜ* TopologicalAbelianization G)
      (rₚ : π₁ᵉᵗ((y ≫ b) ≫ O.ι) →ₜ* AbelianProPQuotient p G),
      (∀ v, r (a v) = TopologicalAbelianization.mk G (q v)) →
      (∀ v, (primaryQuotientPair p (TopologicalAbelianization G) (r v)).1 =
        rₚ (fundamentalGroupHom O.ι (y ≫ b) v)) →
      HasSmoothProperQuotientCompactifications c O (y ≫ b) r →
      ∃ (u : π₁ᵉᵗ(y ≫ b) →ₜ* Δ) (sp : Quotient (G := Aut (fiber x)) sigma →ₜ* Δ),
        u.comp a = m₀.comp q ∧ sp.comp mη = u.comp α ∧ Function.Surjective sp := by
  intro b Δ m₀ a α mη r rₚ hr hp hC
  obtain ⟨u, sp, hu, hsp, hs, _, _⟩ :=
    exists_genericMixedSpecialization_of_compactifications_with_abelianization
      R p c I O hO x y t hbd q hq sigma hpSigma r rₚ hr hp hC
  exact ⟨u, sp, hu, hsp, hs⟩

end AnabelianGeometry.WeightFiltration

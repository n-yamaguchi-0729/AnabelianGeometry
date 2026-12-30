/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.GenericFirstStageComparison
public import Nyll.ProCGroups.Abelian.SigmaMixedSurjectivity

/-! # Generic mixed surjectivity for the specified relative lifts -/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.FiniteEtale CategoryTheory CategoryTheory.Limits
open CategoryTheory.PreGaloisCategory ProCGroups ProCGroups.Abelian ProCGroups.ProC

open MixedAbelianProSigma

namespace AnabelianGeometry.WeightFiltration

/-- Generic abelian surjectivity and the comparisons on the original first
stages give generic surjectivity onto the closed mixed quotient. -/
theorem surjective_generic_mixedLift_of_compactifications
    {E L : Type} [Field E] [CharZero E] [Field L] [IsAlgClosed L] [Algebra E L]
    (R : ValuationSubring E) [IsDiscreteValuationRing R] [HenselianLocalRing R]
    [HenselianRing R (IsLocalRing.maximalIdeal R)]
    [IsAdicComplete (IsLocalRing.maximalIdeal R) R] [IsAlgClosed (IsLocalRing.ResidueField R)]
    [Algebra R L] [IsScalarTower R E L]
    (p : ℕ) [Fact p.Prime] [CharP (IsLocalRing.ResidueField R) p]
    {C : Scheme} [IsIntegral C] (c : C ⟶ Spec (.of R)) (O : C.Opens) [Nonempty O]
    (hbd : ((Set.range O.ι)ᶜ).Nonempty)
    [Nonempty (pullback (Spec.map (CommRingCat.ofHom (IsLocalRing.residue R)))
      (O.ι ≫ c) : Scheme)]
    [ConnectedSpace (pullback (Spec.algebraMap R L) (O.ι ≫ c) : Scheme)]
    {Ω Λ : Type} [Field Ω] [IsSepClosed Ω] [Field Λ] [IsSepClosed Λ]
    (x : Spec (.of Ω) ⟶ pullback (Spec.algebraMap R L) (O.ι ≫ c))
    (y : Spec (.of Λ) ⟶ (O : Scheme))
    (t : fiber (x ≫ pullback.snd (Spec.algebraMap R L) (O.ι ≫ c)) ≅ fiber y)
    {G : Type 1} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
    (r : π₁ᵉᵗ(y) →ₜ* TopologicalAbelianization G)
    (hC : HasSmoothProperQuotientCompactifications c O y r)
    (sigma : Set ℕ) (hpSigma : p ∉ sigma)
    (u : π₁ᵉᵗ(y) →ₜ* Quotient (G := G) sigma) (hu : Function.Surjective u) :
    let g := pullback.snd (Spec.algebraMap R L) (O.ι ≫ c)
    let α := (ContinuousMonoidHom.ofClass (continuousConjAut t)).comp
      (fundamentalGroupHom g x)
    let m : G →ₜ* Quotient (G := G) sigma :=
      ⟨QuotientGroup.mk' (kernel sigma G), QuotientGroup.continuous_mk⟩
    Function.Surjective (r.comp α) →
    (TopologicalAbelianization.mkₜ _).comp u = (TopologicalAbelianization.map m).comp r →
    Function.Surjective (u.comp α) := by
  intro g α m hr hAb
  apply surjective_mixed_comp_of_finiteStages sigma α r u hu hr hAb
  intro Q hQGrp hQTop hQTopGrp hQFin hQDisc v hv w hw hSurj
  exact abelianProSigmaMap_genericFirstStage_bijective
    R p c O hbd x y t r hC v hv w sigma hpSigma hw hSurj

end AnabelianGeometry.WeightFiltration

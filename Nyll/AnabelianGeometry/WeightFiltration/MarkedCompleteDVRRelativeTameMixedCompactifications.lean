/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.ClosedFirstStageComparison
public import Nyll.ProCGroups.Abelian.SigmaMixedLiftFromFiniteStages

/-! # The relative lift of tame mixed monodromy on the closed fibre -/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.FiniteEtale CategoryTheory Limits
open CategoryTheory.PreGaloisCategory
open ProCGroups ProCGroups.Abelian ProCGroups.ProC MixedAbelianProSigma

namespace AnabelianGeometry.WeightFiltration

/-- The actual compactifications of the specified relative abelian lift
give the relative mixed lift on the closed fibre. -/
theorem existsUnique_relativeTameMixedLift_of_compactifications
    {E L : Type} [Field E] [CharZero E] [Field L] [IsAlgClosed L] [Algebra E L]
    (R : ValuationSubring E) [IsDiscreteValuationRing R] [HenselianLocalRing R]
    [HenselianRing R (IsLocalRing.maximalIdeal R)]
    [IsAdicComplete (IsLocalRing.maximalIdeal R) R] [IsAlgClosed (IsLocalRing.ResidueField R)]
    [Algebra R L] [IsScalarTower R E L]
    (p : ℕ) [Fact p.Prime] [CharP (IsLocalRing.ResidueField R) p]
    {C : Scheme} [IsIntegral C] (c : C ⟶ Spec (.of R)) (O : C.Opens) [Nonempty O]
    (hbd : ((Set.range O.ι)ᶜ).Nonempty)
    [Nonempty (pullback (Spec.algebraMap R L) (O.ι ≫ c) : Scheme)] :
    let s := Spec.map (CommRingCat.ofHom (IsLocalRing.residue R))
    let Xₛ := pullback s (O.ι ≫ c)
    let b := pullback.snd s (O.ι ≫ c)
    ∀ [ConnectedSpace Xₛ] {Ω : Type} [Field Ω] [IsSepClosed Ω]
      (y : Spec (.of Ω) ⟶ Xₛ)
      {G : Type 1} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
      (sigma : Set ℕ) (_ : p ∉ sigma) (t : π₁ᵉᵗ(y) →ₜ* G)
      (_ : Function.Surjective t) (r : π₁ᵉᵗ(y ≫ b) →ₜ* TopologicalAbelianization G)
      (_ : ∀ v, r (fundamentalGroupHom b y v) = TopologicalAbelianization.mk G (t v))
      (_ : HasSmoothProperQuotientCompactifications c O (y ≫ b) r),
    let m₀ : G →ₜ* Quotient (G := G) sigma :=
      ⟨QuotientGroup.mk' (kernel sigma G), QuotientGroup.continuous_mk⟩
    ∃! u : π₁ᵉᵗ(y ≫ b) →ₜ* Quotient (G := G) sigma,
      u.comp (fundamentalGroupHom b y) = m₀.comp t ∧
        (TopologicalAbelianization.mkₜ _).comp u = (TopologicalAbelianization.map m₀).comp r := by
  intro s Xₛ b hConn Ω hK hSep y G hGroup hTop hTopGroup hCompact hT2 hTotal sigma hpSigma t
    ht r hr hC m₀
  let a := fundamentalGroupHom b y
  apply existsUnique_relativeMixedLift_of_finiteStages sigma a t ht r hr
  intro Q hQGroup hQTop hQTopGroup hQFin hQDisc v hv
  let vₐ := TopologicalAbelianization.map v
  have hvₐ : Function.Surjective vₐ := by
    intro d
    obtain ⟨z, rfl⟩ := TopologicalAbelianization.surjective_mk Q d
    obtain ⟨γ, rfl⟩ := hv z
    exact ⟨TopologicalAbelianization.mk G γ, rfl⟩
  have h := finiteAbelianLift_comp a t r hr v
  have hSurj : Function.Surjective ((vₐ.comp r).comp a) :=
    h.symm ▸ ((TopologicalAbelianization.surjective_mk Q).comp (hv.comp ht))
  exact abelianProSigmaMap_closedFirstStage_bijective
    (L := L) R p c O hbd y r hC vₐ hvₐ (v.comp t) sigma hpSigma h hSurj

end AnabelianGeometry.WeightFiltration

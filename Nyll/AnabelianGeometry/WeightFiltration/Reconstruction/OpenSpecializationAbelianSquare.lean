/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.SpecializationFiniteCriterionTransport
public import Nyll.ProCGroups.Abelian.SigmaMixedMap
public import Nyll.ProCGroups.Abelian.SigmaMixedSpecializationAbelianization
public import Nyll.ProCGroups.ProC.Quotients.ClosedNormal

/-! # Compatibility of mixed and abelian specialization under change of fibres -/

@[expose] public section

open ProCGroups ProCGroups.ProC ProCGroups.Abelian ProCGroups.Abelian.MixedAbelianProSigma

namespace AnabelianGeometry.WeightFiltration

universe u

variable {G G' H H' : Type u} [Group G] [Group G'] [Group H] [Group H']
  [TopologicalSpace G] [TopologicalSpace G'] [TopologicalSpace H] [TopologicalSpace H']
  [IsTopologicalGroup G] [IsTopologicalGroup G'] [IsTopologicalGroup H] [IsTopologicalGroup H']
  [CompactSpace G] [CompactSpace G'] [CompactSpace H] [CompactSpace H']
  (sigma : Set ℕ)

local notation "M[" T "]" => MixedAbelianProSigma.Quotient (G := T) sigma
local notation "Ab[" T "]" => TopologicalAbelianization T
local notation "a[" T "]" => TopologicalAbelianization.map (MixedAbelianProSigma.mk (G := T) sigma)

/-- If the closed fibre surjects onto the relative group, the mixed and
abelian lifts with the same closed representatives induce one specialization.
The closed projection has this surjectivity in residue characteristic zero. -/
theorem abelianizationMap_specialization_of_surjective_closed_fibre
    {C T : Type u} [Group C] [Group T] [TopologicalSpace C] [TopologicalSpace T]
    (a : C →ₜ* T) (ha : Function.Surjective a) (q : C →ₜ* H)
    (α : G →ₜ* T) (u : T →ₜ* M[H]) (r : T →ₜ* Ab[H])
    (hu : u.comp a = (MixedAbelianProSigma.mk sigma).comp q)
    (hr : ∀ z, r (a z) = TopologicalAbelianization.mk H (q z))
    (s : M[G] →ₜ* M[H])
    (hs : s.comp (MixedAbelianProSigma.mk sigma) = u.comp α) :
    (TopologicalAbelianization.map s).comp (a[G]) =
      (a[H]).comp (TopologicalAbelianization.lift (r.comp α)) := by
  apply abelianizationMap_specialization_comp _ _ α u s hs r
  apply ContinuousMonoidHom.ext
  intro z
  obtain ⟨w, rfl⟩ := ha z
  change TopologicalAbelianization.mk M[H] (u (a w)) = a[H] (r (a w))
  rw [hr, show u (a w) = MixedAbelianProSigma.mk sigma (q w) from DFunLike.congr_fun hu w]
  rfl

/-- A common generic projection and a common closed comparison transport the
abelianization identity for the mixed specialization to the original fibres. -/
theorem abelianizationMap_openSpecialization_of_fibreComparisons
    (q : G →ₜ* G') (e : M[G] ≃ₜ* M[G']) (E : Ab[G] ≃ₜ* Ab[G'])
    (he : ∀ z, e (MixedAbelianProSigma.mk sigma z) = MixedAbelianProSigma.mk sigma (q z))
    (hE : ∀ z, E (TopologicalAbelianization.mk G z) = TopologicalAbelianization.mk G' (q z))
    (v : H ≃ₜ* H') (s : M[G] →ₜ* M[H]) (t : M[G'] →ₜ* M[H'])
    (f : Ab[G] →ₜ* Ab[H]) (g : Ab[G'] →ₜ* Ab[H'])
    (hsq : (TopologicalAbelianization.map s).comp (a[G]) = (a[H]).comp f)
    (ht : ∀ z, t (e z) = MixedAbelianProSigma.congr sigma v (s z))
    (hg : ∀ z, g (E z) = TopologicalAbelianization.congr v (f z)) :
    (TopologicalAbelianization.map t).comp (a[G']) = (a[H']).comp g := by
  have hgen (z : Ab[G]) :
      a[G'] (E z) = TopologicalAbelianization.congr e (a[G] z) := by
    obtain ⟨w, rfl⟩ := TopologicalAbelianization.surjective_mk G z
    rw [hE]
    exact congrArg (TopologicalAbelianization.mk M[G']) (he w).symm
  let V := MixedAbelianProSigma.congr sigma v
  have hclosed (z : Ab[H]) :
      TopologicalAbelianization.congr V (a[H] z) = a[H'] (TopologicalAbelianization.congr v z) := by
    obtain ⟨w, rfl⟩ := TopologicalAbelianization.surjective_mk H z
    exact congrArg (TopologicalAbelianization.mk M[H'])
      (MixedAbelianProSigma.congr_apply_mk sigma v w)
  have hmix (z : Ab[M[G]]) :
      TopologicalAbelianization.map t (TopologicalAbelianization.congr e z) =
        TopologicalAbelianization.congr V (TopologicalAbelianization.map s z) := by
    obtain ⟨w, rfl⟩ := TopologicalAbelianization.surjective_mk M[G] z
    exact congrArg (TopologicalAbelianization.mk M[H']) (ht w)
  apply ContinuousMonoidHom.ext
  intro z
  obtain ⟨w, rfl⟩ := E.surjective z
  change TopologicalAbelianization.map t (a[G'] (E w)) = a[H'] (g (E w))
  calc
    _ = TopologicalAbelianization.map t (TopologicalAbelianization.congr e (a[G] w)) :=
      congrArg (TopologicalAbelianization.map t) (hgen w)
    _ = TopologicalAbelianization.congr V (TopologicalAbelianization.map s (a[G] w)) := hmix _
    _ = TopologicalAbelianization.congr V (a[H] (f w)) :=
      congrArg (TopologicalAbelianization.congr V) (DFunLike.congr_fun hsq w)
    _ = a[H'] (TopologicalAbelianization.congr v (f w)) := hclosed _
    _ = a[H'] (g (E w)) := congrArg (a[H']) (hg w).symm

/-- The same abelian square and finite criterion make the mixed specialization
bijective when the full abelian specialization has trivial kernel. -/
theorem mixedSpecialization_bijective_of_injective_abelianSpecialization
    [T2Space G] [T2Space H] [TotallyDisconnectedSpace G]
    (s : M[G] →ₜ* M[H]) (f : Ab[G] →ₜ* Ab[H]) (hs : Function.Surjective s)
    (hc : FiniteSpecializationFactorCriterion s) (hf : Function.Injective f)
    (h : (TopologicalAbelianization.map s).comp (a[G]) = (a[H]).comp f) : Function.Bijective s := by
  let : IsClosed (kernel sigma G : Set G) := kernel_isClosed sigma
  let : IsClosed (kernel sigma H : Set H) := kernel_isClosed sigma
  let : T2Space M[G] := QuotientGroup.instT2Space
  let : T2Space M[H] := QuotientGroup.instT2Space
  let : TotallyDisconnectedSpace M[G] :=
    totallyDisconnectedSpace_quotient_closedNormal (kernel sigma G) (kernel_isClosed sigma)
  have hG := abelianizationMap_mixedQuotient_bijective (G := G) sigma
  have hH := abelianizationMap_mixedQuotient_bijective (G := H) sigma
  have hinj : Function.Injective (TopologicalAbelianization.map s) := by
    intro x y he
    obtain ⟨x₀, rfl⟩ := hG.surjective x
    obtain ⟨y₀, rfl⟩ := hG.surjective y
    have hxy : a[H] (f x₀) = a[H] (f y₀) :=
      (DFunLike.congr_fun h x₀).symm.trans (he.trans (DFunLike.congr_fun h y₀))
    exact congrArg (a[G]) (hf (hH.injective hxy))
  exact ⟨injective_of_finiteSpecializationFactorCriterion s hs hc hinj, hs⟩

/-- A finite quotient factors through the mixed specialization exactly when
its induced map from the original full abelianization kills the kernel of the
full abelian specialization. -/
theorem finiteSpecializationFactorCriterion_on_originalAbelianization
    [T2Space G] [T2Space H]
    (s : M[G] →ₜ* M[H]) (f : Ab[G] →ₜ* Ab[H]) (hc : FiniteSpecializationFactorCriterion s)
    (h : (TopologicalAbelianization.map s).comp (a[G]) = (a[H]).comp f)
    (Q : Type u) [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
    [Finite Q] [DiscreteTopology Q]
    (π : M[G] →ₜ* Q) (hπ : Function.Surjective π) :
    (∃ r : M[H] →ₜ* Q, r.comp s = π) ↔
      f.ker ≤ ((TopologicalAbelianization.map π).comp (a[G])).ker := by
  have hG := abelianizationMap_mixedQuotient_bijective (G := G) sigma
  have hH := abelianizationMap_mixedQuotient_bijective (G := H) sigma
  have hs (z : Ab[G]) : (TopologicalAbelianization.map s) (a[G] z) = 1 ↔ f z = 1 :=
    (congrArg (· = 1) (DFunLike.congr_fun h z)).to_iff.trans (map_eq_one_iff (a[H]) hH.injective)
  refine (hc Q π hπ).trans ⟨?_, ?_⟩
  · intro hk z hz
    exact hk (show (TopologicalAbelianization.map s) (a[G] z) = 1 from (hs z).mpr hz)
  · intro hk z hz
    obtain ⟨w, rfl⟩ := hG.surjective z
    exact hk (show f w = 1 from (hs w).mp hz)

end AnabelianGeometry.WeightFiltration

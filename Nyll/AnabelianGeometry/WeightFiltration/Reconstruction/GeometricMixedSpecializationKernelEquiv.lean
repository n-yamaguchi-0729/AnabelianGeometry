/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.SpecializationKernelFormula
public import Nyll.ProCGroups.Abelian.SigmaMixedSpecializationTransport
public import Nyll.ProCGroups.ProC.Quotients.ClosedNormal

/-! # Geometric comparison of mixed specialization maps -/

@[expose] public section

open ProCGroups ProCGroups.ProC ProCGroups.Abelian ProCGroups.Abelian.MixedAbelianProSigma

namespace AnabelianGeometry.WeightFiltration

universe u

variable {G G' H H' : Type u} [Group G] [Group G'] [Group H] [Group H']
  [TopologicalSpace G] [TopologicalSpace G'] [TopologicalSpace H] [TopologicalSpace H']
  [IsTopologicalGroup G] [IsTopologicalGroup G'] [IsTopologicalGroup H] [IsTopologicalGroup H']
  [CompactSpace G] [CompactSpace G'] [CompactSpace H] [CompactSpace H']
  [T2Space G] [T2Space H] [T2Space H'] [TotallyDisconnectedSpace G]
  (sigma : Set ℕ)

local notation "M[" X "]" => MixedAbelianProSigma.Quotient (G := X) sigma
local notation "Ab[" X "]" => TopologicalAbelianization X
local notation "a[" X "]" => TopologicalAbelianization.map (MixedAbelianProSigma.mk (G := X) sigma)

/-- The original mixed specialization surjections have a unique
commuting comparison if the given generic comparison identifies the
kernels of their full abelian specializations. -/
theorem existsUnique_geometricMixedSpecializationEquiv_of_abelianKernel
    (s : M[G] →ₜ* M[H]) (t : M[G'] →ₜ* M[H'])
    (hs : Function.Surjective s) (ht : Function.Surjective t)
    (hc : FiniteSpecializationFactorCriterion s) (hd : FiniteSpecializationFactorCriterion t)
    (e : M[G] ≃ₜ* M[G']) (E : Ab[G] ≃ₜ* Ab[G']) (f : Ab[G] →ₜ* Ab[H]) (g : Ab[G'] →ₜ* Ab[H'])
    (hsq : (TopologicalAbelianization.map s).comp (a[G]) = (a[H]).comp f)
    (htq : (TopologicalAbelianization.map t).comp (a[G']) = (a[H']).comp g)
    (he : ∀ x, TopologicalAbelianization.congr e (a[G] x) = a[G'] (E x))
    (hk : f.ker = g.ker.comap E.toMulEquiv.toMonoidHom) :
    ∃! v : M[H] ≃ₜ* M[H'],
      ∀ x : M[G], v (s x) = t (e x) := by
  let t' := t.comp (ContinuousMonoidHom.ofClass e)
  let : TotallyDisconnectedSpace M[G] :=
    totallyDisconnectedSpace_quotient_closedNormal (kernel sigma G) (kernel_isClosed sigma)
  have hker := ker_abelianizationMap_mixedSpecialization_comp_equiv sigma s t e E f g hsq htq he hk
  have hFactor (F : Type u) [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
      (c : M[G] →ₜ* F) (hf : FiniteSpecializationFactorCriterion c)
      (U : OpenNormalSubgroup M[G])
      (hU : (TopologicalAbelianization.map c).ker ≤
        (TopologicalAbelianization.map U.quotientProj).ker) :
      c.ker ≤ (U : Subgroup M[G]) := by
    intro z hz
    obtain ⟨r, hr⟩ :=
      (hf (M[G] ⧸ (U : Subgroup M[G])) U.quotientProj U.quotientProj_surjective).2 hU
    apply OpenNormalSubgroup.quotientProj_eq_one_iff.mp
    have h := DFunLike.congr_fun hr z
    change r (c z) = U.quotientProj z at h
    rw [show c z = 1 from hz, map_one] at h
    exact h.symm
  have hc' := hFactor _ s hc
  have hd' := hFactor _ t' (finiteSpecializationFactorCriterion_comp_equiv t e hd)
  have ht' : Function.Surjective t' := ht.comp e.surjective
  obtain ⟨u, hu, huniq⟩ :=
    existsUnique_specializationEquiv_of_eq_abelianization_kernel s t' hs ht' hker hc' hd'
  exact ⟨u, DFunLike.congr_fun hu, fun v hv => huniq v (ContinuousMonoidHom.ext hv)⟩

end AnabelianGeometry.WeightFiltration

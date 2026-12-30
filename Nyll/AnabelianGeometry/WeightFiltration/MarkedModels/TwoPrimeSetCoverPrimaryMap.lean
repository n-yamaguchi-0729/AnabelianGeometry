module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AnabelianGeometry.WeightFiltration.MarkedModels.TwoPrimeSetCoverPrimary

/-! # Injectivity of the primary quotient map on an actual open cover -/

@[expose] public section

noncomputable section

open ProCGroups ProCGroups.ProC

namespace ProCGroups.Abelian.MixedAbelianProSigma.TwoPrimeSet

universe u

variable {G Q : Type u}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
  [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [T2Space Q]
  (f : G →ₜ* Q) (H : OpenSubgroup Q)

local notation "B" => Subgroup.comap (ContinuousMonoidHom.toMonoidHom f) (OpenSubgroup.toSubgroup H)

variable (sigma sigma' : Set ℕ) (hsub : sigma ⊆ sigma') (p : ℕ) [Fact p.Prime] (hp : p ∈ sigma)
  (hf : Function.Surjective f) (hk : f.toMonoidHom.ker = kernel sigma sigma' G)

include hsub hp hf hk in
/-- The map on original geometric representatives is injective on the primary
abelianization. This is the geometric input of arithmetic cover retention. -/
theorem coverGeometricPrimaryMap_injective [Subgroup.Normal B] [IsMulCommutative (G ⧸ B)]
    (hdeck : HasOpenNormalBasisInClass (FiniteGroupClass.sigmaGroup sigma') (G ⧸ B)) :
    let _ : CompactSpace B :=
      (H.isClosed.preimage f.continuous).isClosedEmbedding_subtypeVal.compactSpace
    Function.Injective
      (AbelianProPQuotient.map p (ContinuousMonoidHom.restrictPreimage f H.toSubgroup)) := by
  intro hB
  let d := ContinuousMonoidHom.restrictPreimage f H.toSubgroup
  let E := coverGeometricPrimaryEquiv f H sigma sigma' hsub p hp hf hk hdeck
  have h (a : AbelianProPQuotient p B) : E a = AbelianProPQuotient.map p d a := by
    obtain ⟨x, rfl⟩ := AbelianProPQuotient.surjective_mk p B a
    exact coverGeometricPrimaryEquiv_apply_mk f H sigma sigma' hsub p hp hf hk hdeck x
  intro x y hxy
  apply E.injective
  exact (h x).trans (hxy.trans (h y).symm)

end ProCGroups.Abelian.MixedAbelianProSigma.TwoPrimeSet

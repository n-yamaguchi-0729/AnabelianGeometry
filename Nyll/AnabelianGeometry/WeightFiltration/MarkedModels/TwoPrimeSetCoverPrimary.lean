module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.EtaleFundamentalGroups.GeometricFiber.TwoPrimeSetCover
public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.MarkedQuotients.TwoPrimeSetArithmeticPrimary

/-! # Primary abelianizations on the actual open cover subgroups -/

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
/-- The primary comparison for a cover of a specified maximal mixed quotient,
computed on the original subgroup preimage. -/
def coverGeometricPrimaryEquiv [Subgroup.Normal B] [IsMulCommutative (G ⧸ B)]
    (hdeck : HasOpenNormalBasisInClass (FiniteGroupClass.sigmaGroup sigma') (G ⧸ B)) :
    AbelianProPQuotient p B ≃ₜ* AbelianProPQuotient p H.toSubgroup := by
  let q := ContinuousMonoidHom.restrictPreimage f H.toSubgroup
  have hclosed : IsClosed (B : Set G) := H.isClosed.preimage f.continuous
  let : CompactSpace B := hclosed.isClosedEmbedding_subtypeVal.compactSpace
  apply AbelianProPQuotient.equivOfSurjectiveKernelLe p q
    (ContinuousMonoidHom.restrictPreimage_surjective f hf H.toSubgroup)
  intro g hg
  have hretained := coverKernel_le_ker sigma sigma' hsub hclosed hdeck
  have hprimary : AbelianProSigmaQuotient.kernel sigma B ≤ AbelianProPQuotient.kernel p B :=
    AbelianProSigmaQuotient.kernel_le_ker sigma (AbelianProPQuotient.mk p B)
      ((AbelianProPQuotient.hasOpenNormalBasisInClass p B).mono
        (fun {A} _ hA => FiniteGroupClass.sigmaGroup_mono (Set.singleton_subset_iff.mpr hp)
          ((FiniteGroupClass.sigmaGroup_singleton_iff_pGroup p A).mpr hA)))
  apply hprimary
  apply hretained
  change g.val ∈ kernel sigma sigma' G
  rw [← hk]
  exact ContinuousMonoidHom.restrictPreimage_eq_one_iff.mp hg

/-- The cover comparison is induced by the original geometric projection. -/
theorem coverGeometricPrimaryEquiv_apply_mk [Subgroup.Normal B] [IsMulCommutative (G ⧸ B)]
    (hdeck : HasOpenNormalBasisInClass (FiniteGroupClass.sigmaGroup sigma') (G ⧸ B)) (g : B) :
    coverGeometricPrimaryEquiv f H sigma sigma' hsub p hp hf hk hdeck
        (AbelianProPQuotient.mk p B g) =
      AbelianProPQuotient.mk p H.toSubgroup
        (ContinuousMonoidHom.restrictPreimage f H.toSubgroup g) :=
  rfl

local instance coverPreimage_compactSpace : CompactSpace B :=
  (H.isClosed.preimage f.continuous).isClosedEmbedding_subtypeVal.compactSpace

local instance coverImage_compactSpace [CompactSpace Q] : CompactSpace H.toSubgroup :=
  H.isClosed.isClosedEmbedding_subtypeVal.compactSpace

/-- Equivariance on the retained primary groups follows from the same commuting
square on the actual cover subgroups. -/
theorem coverGeometricPrimaryEquiv_naturality [CompactSpace Q]
    [Subgroup.Normal B] [IsMulCommutative (G ⧸ B)]
    (hdeck : HasOpenNormalBasisInClass (FiniteGroupClass.sigmaGroup sigma') (G ⧸ B))
    (a : B →ₜ* B) (b : H.toSubgroup →ₜ* H.toSubgroup)
    (h : ∀ x, ContinuousMonoidHom.restrictPreimage f H.toSubgroup (a x) =
      b (ContinuousMonoidHom.restrictPreimage f H.toSubgroup x))
    (d : AbelianProPQuotient p B) :
    coverGeometricPrimaryEquiv f H sigma sigma' hsub p hp hf hk hdeck
        (AbelianProPQuotient.map p a d) =
      AbelianProPQuotient.map p b (coverGeometricPrimaryEquiv f H sigma sigma' hsub p hp hf hk
        hdeck d) := by
  obtain ⟨d, rfl⟩ := AbelianProPQuotient.surjective_mk p B d
  simp only [AbelianProPQuotient.map_apply_mk, coverGeometricPrimaryEquiv_apply_mk, h]

end ProCGroups.Abelian.MixedAbelianProSigma.TwoPrimeSet

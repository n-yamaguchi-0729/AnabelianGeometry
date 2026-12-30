/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Topologies.ContinuousOuterCongr
public import Nyll.GaloisCohomology.Topology.OpenConstantField

/-! # The finite constant field of an open outer subgroup -/

public section

noncomputable section

open ProCGroups ProCGroups.ContinuousAut

namespace AnabelianGeometry.ArithmeticIsomorphisms

/-- Given an open outer subgroup, the whole outer Galois image over a finite
extension lies in it. Commuting with the subgroup implies commuting with the
arithmetic representatives over that extension. -/
theorem exists_finiteIntermediateField_of_open_outer_action
    {k κ P : Type*} [Field k] [Field κ] [Algebra k κ] [IsGalois k κ]
    [Group P] [TopologicalSpace P] [IsTopologicalGroup P] [CompactSpace P]
    (π : P →ₜ* Gal(κ/k)) (hπ : Function.Surjective π)
    (U : OpenSubgroup (Outer π.toMonoidHom.ker))
    (e : π.toMonoidHom.ker ≃ₜ* π.toMonoidHom.ker)
    (he : ∀ u ∈ U, Commute (QuotientGroup.mk' (innerSubgroup π.toMonoidHom.ker)
      (ofContinuousMulEquiv e)) u) :
    ∃ E : IntermediateField k κ, FiniteDimensional k E ∧
      ∀ g : P, π g ∈ E.fixingSubgroup →
        Commute (MulAut.toOuter _ e.toMulEquiv)
          (MulAut.toOuter _ (MulAut.conjNormal g : MulAut π.toMonoidHom.ker)) := by
  have : T2Space Gal(κ/k) := krullTopology_t2
  let D := π.toMonoidHom.ker
  let : CompactSpace D :=
    (ContinuousMonoidHom.isClosed_ker π).isClosedEmbedding_subtypeVal.compactSpace
  let ρ : Gal(κ/k) →ₜ* Outer D := quotientOuterAction π hπ
  let G := U.comap ρ.toMonoidHom ρ.continuous_toFun
  obtain ⟨E, hE, hfix, _⟩ := KummerTheory.exists_finiteIntermediateField_openSubgroup_equiv_apply G
  refine ⟨E, hE, fun g hg => ?_⟩
  have hg' : ρ (π g) ∈ U := by
    change π g ∈ G.toSubgroup
    rw [← hfix]
    exact hg
  have h := (he _ hg').map (algebraicOuter D)
  change Commute (MulAut.toOuter _ e.toMulEquiv)
    (algebraicOuter D (quotientOuterAction π hπ (π g))) at h
  rw [quotientOuterAction_apply] at h
  exact h

/-- Under a continuous identification with the geometric kernel, centralizing
an open outer subgroup implies centralizing a finite constant field's image. -/
theorem exists_finiteIntermediateField_of_open_outer_action_conjugate
    {k κ P G : Type*} [Field k] [Field κ] [Algebra k κ] [IsGalois k κ]
    [Group P] [TopologicalSpace P] [IsTopologicalGroup P] [CompactSpace P]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (π : P →ₜ* Gal(κ/k)) (hπ : Function.Surjective π)
    (e : G ≃ₜ* π.toMonoidHom.ker) (a : ContinuousAut G)
    (U : OpenSubgroup (Outer G))
    (ha : ∀ v ∈ U, Commute v (QuotientGroup.mk' (innerSubgroup G) a)) :
    ∃ E : IntermediateField k κ, FiniteDimensional k E ∧
      ∀ g : P, π g ∈ E.fixingSubgroup →
        Commute (MulAut.toOuter _ (ContinuousAut.congr e a).val)
          (MulAut.toOuter _ (MulAut.conjNormal g : MulAut π.toMonoidHom.ker)) := by
  let J := outerCongr e
  let U' := U.comap J.symm.toMonoidHom J.symm.continuous
  let d := ContinuousAut.congr e a
  apply exists_finiteIntermediateField_of_open_outer_action π hπ U' (toContinuousMulEquiv d)
  intro v hv
  have h := commute_outerCongr_comap_symm e U _ ha v hv
  rw [outerCongr_mk] at h
  exact h.symm

end AnabelianGeometry.ArithmeticIsomorphisms

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Abelian.TopologicalAbelianization
public import Nyll.ProCGroups.ProC.OpenNormalSubgroups.Basic
public import Nyll.ProCGroups.ProC.OpenNormalSubgroups.FilteredFamilies
public import Nyll.ProCGroups.Topologies.ContinuousMulEquiv

/-! # The finite quotient expression for a specialization kernel -/

public section

open ProCGroups ProCGroups.Abelian ProCGroups.ProC

namespace AnabelianGeometry.WeightFiltration

variable {G H : Type*} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
  [IsTopologicalGroup G] [IsTopologicalGroup H] [CompactSpace G] [T2Space H]

/-- Factorization of a finite quotient through a specialization map implies
factorization of its abelianization through the abelian specialization. -/
theorem abelianization_ker_le_of_ker_le_openNormal
    (s : G →ₜ* H) (hs : Function.Surjective s) (U : OpenNormalSubgroup G)
    (hU : s.toMonoidHom.ker ≤ (U : Subgroup G)) :
    (TopologicalAbelianization.map s).toMonoidHom.ker ≤
      (TopologicalAbelianization.map U.quotientProj).toMonoidHom.ker := by
  let q := U.quotientProj
  have hq : s.toMonoidHom.ker ≤ q.toMonoidHom.ker := by
    intro x hx
    exact (OpenNormalSubgroup.mem_ker_quotientProj (U := U)).mpr (hU hx)
  let u := s.toMonoidHom.liftOfSurjective hs ⟨q.toMonoidHom, hq⟩
  have hu (x : G) : u (s x) = q x :=
    s.toMonoidHom.liftOfRightInverse_comp_apply _ _ _ x
  have hcont : Continuous u :=
    ((s.continuous.isClosedMap).isQuotientMap s.continuous hs).continuous_iff.mpr
      (q.continuous.congr fun x => (hu x).symm)
  let f : H →ₜ* G ⧸ (U : Subgroup G) := ⟨u, hcont⟩
  have hf : q = f.comp s := ContinuousMonoidHom.ext fun x => (hu x).symm
  intro x hx
  change TopologicalAbelianization.map q x = 1
  change TopologicalAbelianization.map s x = 1 at hx
  rw [hf, TopologicalAbelianization.map_comp]
  change TopologicalAbelianization.map f (TopologicalAbelianization.map s x) = 1
  rw [hx, map_one]

/-- Once the finite-cover specialization criterion is proved, the kernel
is the intersection of the finite quotient kernels selected by the
abelian specialization alone. -/
theorem ker_eq_sInf_openNormal_over_abelianization
    [T2Space G] [TotallyDisconnectedSpace G]
    (s : G →ₜ* H) (hs : Function.Surjective s)
    (hdescend : ∀ U : OpenNormalSubgroup G,
      (TopologicalAbelianization.map s).toMonoidHom.ker ≤
        (TopologicalAbelianization.map U.quotientProj).toMonoidHom.ker →
      s.toMonoidHom.ker ≤ (U : Subgroup G)) :
    s.toMonoidHom.ker =
      sInf {N : Subgroup G | ∃ U : OpenNormalSubgroup G, (U : Subgroup G) = N ∧
        (TopologicalAbelianization.map s).toMonoidHom.ker ≤
          (TopologicalAbelianization.map U.quotientProj).toMonoidHom.ker} := by
  let K : ClosedSubgroup G := ⟨s.toMonoidHom.ker, s.isClosed_ker⟩
  let : (K : Subgroup G).Normal := inferInstanceAs s.toMonoidHom.ker.Normal
  refine (closedSubgroup_eq_sInf_openNormal K).trans ?_
  congr 1
  ext N
  constructor
  · rintro ⟨hopen, hKN, hnormal⟩
    let U : OpenNormalSubgroup G := ⟨⟨N, hopen⟩, hnormal⟩
    exact ⟨U, rfl, abelianization_ker_le_of_ker_le_openNormal s hs U hKN⟩
  · rintro ⟨U, rfl, hU⟩
    exact ⟨U.toOpenSubgroup.isOpen', hdescend U hU, inferInstance⟩

/-- After identifying the generic groups, the finite-cover criterion
and equality of the abelian specialization kernels determine the unique
identification of the two special groups. -/
theorem existsUnique_specializationEquiv_of_eq_abelianization_kernel
    {J : Type*} [Group J] [TopologicalSpace J] [IsTopologicalGroup J] [T2Space J]
    [T2Space G] [TotallyDisconnectedSpace G]
    (s : G →ₜ* H) (t : G →ₜ* J) (hs : Function.Surjective s) (ht : Function.Surjective t)
    (h : (TopologicalAbelianization.map s).toMonoidHom.ker =
      (TopologicalAbelianization.map t).toMonoidHom.ker)
    (hsource : ∀ U : OpenNormalSubgroup G,
      (TopologicalAbelianization.map s).toMonoidHom.ker ≤
        (TopologicalAbelianization.map U.quotientProj).toMonoidHom.ker →
      s.toMonoidHom.ker ≤ (U : Subgroup G))
    (htarget : ∀ U : OpenNormalSubgroup G,
      (TopologicalAbelianization.map t).toMonoidHom.ker ≤
        (TopologicalAbelianization.map U.quotientProj).toMonoidHom.ker →
      t.toMonoidHom.ker ≤ (U : Subgroup G)) :
    ∃! e : H ≃ₜ* J, (ContinuousMonoidHom.ofClass e).comp s = t := by
  have hker : s.toMonoidHom.ker = t.toMonoidHom.ker := by
    rw [ker_eq_sInf_openNormal_over_abelianization s hs hsource,
      ker_eq_sInf_openNormal_over_abelianization t ht htarget, h]
  let u := s.toMonoidHom.liftOfSurjective hs ⟨t.toMonoidHom, le_of_eq hker⟩
  have hu (x : G) : u (s x) = t x :=
    s.toMonoidHom.liftOfRightInverse_comp_apply _ _ _ x
  have hcont : Continuous u :=
    (s.continuous.isClosedMap.isQuotientMap s.continuous hs).continuous_iff.mpr
      (t.continuous.congr fun x => (hu x).symm)
  have huinj : Function.Injective u := by
    intro a b hab
    obtain ⟨x, rfl⟩ := hs a
    obtain ⟨y, rfl⟩ := hs b
    have hxy : t x = t y := (hu x).symm.trans (hab.trans (hu y))
    have hx : x * y⁻¹ ∈ t.toMonoidHom.ker := by
      change t (x * y⁻¹) = 1
      rw [map_mul, map_inv, hxy, mul_inv_cancel]
    have hy : s (x * y⁻¹) = 1 := MonoidHom.mem_ker.mp (hker.symm ▸ hx)
    exact mul_inv_eq_one.mp (by simpa only [map_mul, map_inv] using hy)
  have husurj : Function.Surjective u := by
    intro z
    obtain ⟨x, rfl⟩ := ht z
    exact ⟨s x, hu x⟩
  let : CompactSpace H := hs.compactSpace s.continuous
  let e := ContinuousMulEquiv.ofBijectiveCompactToT2 u hcont ⟨huinj, husurj⟩
  have he (x : G) : e (s x) = t x := hu x
  refine ⟨e, ContinuousMonoidHom.ext he, fun v hv => ?_⟩
  apply ContinuousMulEquiv.ext
  intro x
  obtain ⟨y, rfl⟩ := hs x
  exact (DFunLike.congr_fun hv y).trans (he y).symm

end AnabelianGeometry.WeightFiltration

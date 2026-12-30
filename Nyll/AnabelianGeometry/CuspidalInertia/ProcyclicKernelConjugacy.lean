module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AnabelianGeometry.CuspidalInertia.AbelianCoverNormalClosure
public import Nyll.ProCGroups.Abelian.ConjugationDifferenceIntersection
public import Nyll.ProCGroups.Abelian.SubgroupCommutator

/-! # Conjugacy of lifts of a procyclic generator

The abelian-kernel case of Lemma 2.2 used in the final conjugacy step of
Proposition 5.4 of Naganori Yamaguchi, *Metabelian geometry over hyperbolic curves*.
-/

@[expose] public section

open ProCGroups.Abelian
open scoped IsMulCommutative commutatorElement

namespace AnabelianGeometry.CuspidalInertia

variable {G C : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G]
  [Group C] [TopologicalSpace C] [IsTopologicalGroup C] [T2Space C]

/-- Two lifts of a dense cyclic generator with equal abelianizations
are conjugate by an element of the commutative kernel. -/
theorem exists_kernel_conjugacy_of_eq_abelianization
    (q : G →ₜ* C) [IsMulCommutative q.toMonoidHom.ker]
    (y z : G) (hgen : (Subgroup.zpowers (q y)).topologicalClosure = ⊤)
    (hzy : TopologicalAbelianization.mk G z = TopologicalAbelianization.mk G y) :
    ∃ a ∈ q.toMonoidHom.ker, z = a * y * a⁻¹ := by
  let N := q.toMonoidHom.ker
  let Y := (Subgroup.zpowers y).topologicalClosure
  let D := conjugationDifferenceImage N y
  have hmaps : Y.map q.toMonoidHom = ⊤ :=
    (ContinuousMonoidHom.map_closure_zpowers q y).trans hgen
  have hcover (g : G) : ∃ n ∈ N, ∃ t ∈ Y, n * t = g := by
    obtain ⟨t, ht, htg⟩ := hmaps.symm ▸ (Subgroup.mem_top (q g))
    refine ⟨g * t⁻¹, ?_, t, ht, inv_mul_cancel_right _ _⟩
    change q.toMonoidHom (g * t⁻¹) = 1
    rw [map_mul, map_inv, htg]
    exact mul_inv_cancel (q g)
  have hDN : D ≤ N := by
    rintro _ ⟨a, rfl⟩
    exact (conjugationDifference N y a).property
  have hcommN (a : G) (ha : a ∈ N) (b : G) (hb : b ∈ N) : a * b = b * a :=
    congrArg Subtype.val (mul_comm (⟨a, ha⟩ : N) ⟨b, hb⟩)
  have hcommY (a : G) (ha : a ∈ Y) (b : G) (hb : b ∈ Y) : a * b = b * a :=
    congrArg Subtype.val (mul_comm (⟨a, ha⟩ : Y) ⟨b, hb⟩)
  have hyY : y ∈ Y := Subgroup.le_topologicalClosure _ (Subgroup.mem_zpowers y)
  have hclosedD : IsClosed (D : Set G) := by
    have hN : IsClosed (N : Set G) := isClosed_eq q.continuous continuous_const
    let : CompactSpace N := isCompact_iff_compactSpace.mp hN.isCompact
    change IsClosed (Set.range
      (fun a : N => y * (a : G) * y⁻¹ / (a : G)))
    exact (((continuous_const.mul continuous_subtypeVal).mul continuous_const).div'
      continuous_subtypeVal).isClosedMap.isClosed_range
  let : D.Normal := by
    constructor
    intro x hx g
    obtain ⟨n, hn, t, ht, rfl⟩ := hcover g
    let e := MulAut.conj t
    have he : e y = y := by
      change t * y * t⁻¹ = y
      rw [hcommY t ht y hyY, mul_inv_cancel_right]
    have hmap : D.map e.toMonoidHom = D :=
      (conjugationDifferenceImage_map N N e (Subgroup.Normal.map_conj_eq N t) y).trans
        (congrArg (conjugationDifferenceImage N) he)
    have hx' : e x ∈ D := hmap ▸ ⟨x, hx, rfl⟩
    have hn' : n * e x = e x * n := hcommN n hn (e x) (hDN hx')
    have heq : (n * t) * x * (n * t)⁻¹ = e x := by
      calc
        (n * t) * x * (n * t)⁻¹ = n * e x * n⁻¹ := by
          change (n * t) * x * (n * t)⁻¹ = n * (t * x * t⁻¹) * n⁻¹
          group
        _ = e x := by rw [hn', mul_inv_cancel_right]
    exact heq.symm ▸ hx'
  let : IsClosed (D : Set G) := hclosedD
  let r : G →ₜ* G ⧸ D := ⟨QuotientGroup.mk' D, QuotientGroup.continuous_mk⟩
  have hcross (n : G) (hn : n ∈ N) (t : G) (ht : t ∈ Y) : Commute (r n) (r t) := by
    have hy : ⁅y, n⁆ ∈ D := by
      refine ⟨⟨n, hn⟩, ?_⟩
      change y * n * y⁻¹ / n = ⁅y, n⁆
      rw [div_eq_mul_inv, commutatorElement_def]
    have hcomm : Commute (r y) (r n) := by
      apply commutatorElement_eq_one_iff_commute.mp
      rw [← map_commutatorElement r]
      exact (QuotientGroup.eq_one_iff _).mpr hy
    let L := (Subgroup.centralizer ({r n} : Set (G ⧸ D))).comap r.toMonoidHom
    have hL : IsClosed (L : Set G) := (Set.isClosed_centralizer _).preimage r.continuous
    have hsub : Y ≤ L := (Subgroup.zpowers y).topologicalClosure_minimal
      (Subgroup.zpowers_le.mpr (Subgroup.mem_centralizer_singleton_iff.mpr hcomm.eq)) hL
    exact (Subgroup.mem_centralizer_singleton_iff.mp (hsub ht)).symm
  have hD : Subgroup.closedCommutator G ≤ D := by
    apply Subgroup.topologicalClosure_minimal _ ?_ hclosedD
    change ⁅(⊤ : Subgroup G), (⊤ : Subgroup G)⁆ ≤ D
    apply Subgroup.commutator_le.mpr
    intro a _ b _
    obtain ⟨n, hn, t, ht, rfl⟩ := hcover a
    obtain ⟨m, hm, u, hu, rfl⟩ := hcover b
    apply (QuotientGroup.eq_one_iff _).mp
    change r ⁅n * t, m * u⁆ = 1
    rw [map_commutatorElement r, map_mul, map_mul]
    apply commutatorElement_eq_one_iff_commute.mpr
    have hnm : Commute (r n) (r m) := (show Commute n m from hcommN n hn m hm).map r
    have htu : Commute (r t) (r u) := (show Commute t u from hcommY t ht u hu).map r
    exact (hnm.mul_right (hcross n hn u hu)).mul_left
      ((hcross m hm t ht).symm.mul_right htu)
  have hmem : y * z⁻¹ ∈ D := by
    apply hD
    apply TopologicalAbelianization.mk_eq_one_iff.mp
    rw [map_mul, map_inv, hzy, mul_inv_cancel]
  obtain ⟨a, ha⟩ := hmem
  refine ⟨a, a.property, ?_⟩
  change y * (a : G) * y⁻¹ / (a : G) = y * z⁻¹ at ha
  have h := congrArg (fun b : G => b⁻¹ * y) ha
  calc
    z = (y * z⁻¹)⁻¹ * y := by group
    _ = (y * (a : G) * y⁻¹ / (a : G))⁻¹ * y := h.symm
    _ = (a : G) * y * (a : G)⁻¹ := by
      rw [div_eq_mul_inv]
      group

variable [TotallyDisconnectedSpace G]

/-- The last group-theoretic step of Proposition 5.4. Equal abelianizations
on a cofinal tower above the cyclic inverse image give conjugacy by the
original geometric commutator subgroup. -/
theorem exists_commutator_conjugacy_of_eq_on_cofinal_abelianCovers
    (hmet : ∀ a ∈ Subgroup.closedCommutator G, ∀ b ∈ Subgroup.closedCommutator G,
      a * b = b * a)
    (y z : G) (hz : TopologicalAbelianization.mk G z = TopologicalAbelianization.mk G y)
    (H : ℕ → OpenSubgroup G) :
    let f := TopologicalAbelianization.mkₜ G
    let K := (Subgroup.zpowers (f y)).topologicalClosure.comap f.toMonoidHom
    ∀ (_ : ∀ V : OpenSubgroup G, K ≤ (V : Subgroup G) →
        ∃ n, (H n : Subgroup G) ≤ (V : Subgroup G))
      (_ : ∀ n, z * y⁻¹ ∈ ⁅(H n : Subgroup G), (H n : Subgroup G)⁆.topologicalClosure),
      ∃ a ∈ Subgroup.closedCommutator G, z = a * y * a⁻¹ := by
  intro f K hcofinal hclasses
  let C := (Subgroup.zpowers (f y)).topologicalClosure
  have hclosedK : IsClosed (K : Set G) := (Subgroup.isClosed_topologicalClosure _).preimage
    f.continuous
  let L : ClosedSubgroup G := ⟨K, hclosedK⟩
  have hyK : y ∈ K := Subgroup.le_topologicalClosure _ (Subgroup.mem_zpowers _)
  have hzK : z ∈ K := by
    change f z ∈ C
    have h : f z = f y := hz
    rw [h]
    exact hyK
  let yK : K := ⟨y, hyK⟩
  let zK : K := ⟨z, hzK⟩
  let I : Empty → ClosedSubgroup G := Empty.elim
  have hrel (V : Subgroup G) : relativeCuspNormalClosure I V = ⁅V, V⁆.topologicalClosure := by
    have hgen : relativeCuspGenerators I V = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro _ ⟨_, i, _⟩
      exact i.elim
    unfold relativeCuspNormalClosure
    rw [hgen, Subgroup.normalClosure_empty, sup_bot_eq]
  have hd : z * y⁻¹ ∈ relativeCuspNormalClosure I L :=
    (mem_relativeCuspNormalClosure_iff_forall_openOvergroup I L (z * y⁻¹)).mpr (by
      intro V hV
      obtain ⟨n, hn⟩ := hcofinal V hV
      rw [hrel]
      exact Subgroup.topologicalClosure_mono (Subgroup.commutator_mono hn hn) (hclasses n))
  change z * y⁻¹ ∈ relativeCuspNormalClosure I K at hd
  rw [hrel, ← map_closedCommutator_subtype K hclosedK] at hd
  obtain ⟨d, hd', hdeq⟩ := hd
  have he : d = zK * yK⁻¹ := Subtype.ext hdeq
  have hab : TopologicalAbelianization.mk K zK = TopologicalAbelianization.mk K yK := by
    have h := TopologicalAbelianization.mk_eq_one_iff.mpr hd'
    rw [he, map_mul, map_inv] at h
    exact mul_inv_eq_one.mp h
  let q : K →ₜ* C :=
    ⟨(f.toMonoidHom.comp K.subtype).codRestrict C (fun a => a.property),
      (f.continuous.comp continuous_subtypeVal).subtype_mk _⟩
  let : CompactSpace K := isCompact_iff_compactSpace.mp hclosedK.isCompact
  let : CompactSpace C := isCompact_iff_compactSpace.mp
    (Subgroup.isClosed_topologicalClosure _).isCompact
  let : IsMulCommutative q.toMonoidHom.ker := ⟨⟨fun a b => by
    apply Subtype.ext
    apply Subtype.ext
    change (a.val : G) * (b.val : G) = (b.val : G) * (a.val : G)
    have ha := congrArg Subtype.val a.property
    have hb := congrArg Subtype.val b.property
    exact hmet _ (TopologicalAbelianization.mk_eq_one_iff.mp ha)
      _ (TopologicalAbelianization.mk_eq_one_iff.mp hb)⟩⟩
  let i : C →ₜ* TopologicalAbelianization G := ⟨C.subtype, continuous_subtypeVal⟩
  have hgen : (Subgroup.zpowers (q yK)).topologicalClosure = ⊤ := by
    apply Subgroup.map_injective (f := i.toMonoidHom) Subtype.val_injective
    rw [ContinuousMonoidHom.map_closure_zpowers i, Subgroup.map_top]
    exact C.range_subtype.symm
  obtain ⟨a, ha, h⟩ := exists_kernel_conjugacy_of_eq_abelianization q yK zK hgen hab
  refine ⟨a.val, TopologicalAbelianization.mk_eq_one_iff.mp (congrArg Subtype.val ha), ?_⟩
  exact congrArg Subtype.val h

end AnabelianGeometry.CuspidalInertia

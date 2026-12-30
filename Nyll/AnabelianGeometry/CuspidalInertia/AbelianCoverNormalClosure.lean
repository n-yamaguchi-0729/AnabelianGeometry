module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AnabelianGeometry.CuspidalInertia.ClosedSubgroupSeparation
public import Nyll.AnabelianGeometry.CuspidalInertia.PrimitiveInertiaImageComparison
public import Nyll.ProCGroups.Abelian.TopologicalAbelianization
public import Nyll.ProCGroups.FiniteGroups.StandardClasses
public import Nyll.ProCGroups.FiniteStepSolvableQuotients.ActualMetabelianAbelianization
public import Nyll.ProCGroups.Topologies.TopologicallyCharacteristicSubgroups

/-! # Normal generation in the abelian-cover tests

Lemma 5.1 of Naganori Yamaguchi,
*Metabelian geometry over hyperbolic curves*.
-/

@[expose] public section

open ProCGroups ProCGroups.ProC ProCGroups.Abelian
open ProCGroups.FiniteStepSolvableQuotients
open scoped commutatorElement

namespace AnabelianGeometry.CuspidalInertia

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable {L : Type*}

/-- The boundary generators lying in the given subgroup. -/
def relativeCuspGenerators (I : L → ClosedSubgroup G) (H : Subgroup G) : Set G :=
  {x | x ∈ H ∧ ∃ i, x ∈ I i}

/-- The closed join of the commutator of the cover's subgroup and the
ambient normal closure of its cusp generators. -/
def relativeCuspNormalClosure (I : L → ClosedSubgroup G) (H : Subgroup G) : Subgroup G :=
  (⁅H, H⁆ ⊔ Subgroup.normalClosure (relativeCuspGenerators I H)).topologicalClosure

private theorem relativeCuspNormalClosure_map
    {Q : Type*} [Group Q] [TopologicalSpace Q] [DiscreteTopology Q]
    (q : G →ₜ* Q) (hq : Function.Surjective q)
    (I : L → ClosedSubgroup G) (H : Subgroup G) :
    (relativeCuspNormalClosure I H).map q.toMonoidHom =
      ⁅H.map q.toMonoidHom, H.map q.toMonoidHom⁆ ⊔
        Subgroup.normalClosure (q '' relativeCuspGenerators I H) := by
  let A := ⁅H, H⁆ ⊔ Subgroup.normalClosure (relativeCuspGenerators I H)
  change A.topologicalClosure.map q.toMonoidHom = _
  have ht : A.topologicalClosure.map q.toMonoidHom = A.map q.toMonoidHom :=
    le_antisymm (Subgroup.map_topologicalClosure_le_of_map_le q.continuous_toFun le_rfl
      (isClosed_discrete _)) (Subgroup.map_mono (Subgroup.le_topologicalClosure A))
  rw [ht]
  change (⁅H, H⁆ ⊔ Subgroup.normalClosure (relativeCuspGenerators I H)).map q.toMonoidHom = _
  rw [Subgroup.map_sup, Subgroup.map_commutator,
    Subgroup.map_normalClosure _ q.toMonoidHom hq]
  rfl

variable [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] [Finite L]

/-- One open overgroup simultaneously preserves the images of the closed
subgroup and all its cusp intersections in a given finite quotient. -/
private theorem exists_openOvergroup_with_same_cusp_images
    (I : L → ClosedSubgroup G) (K : ClosedSubgroup G) (U : OpenNormalSubgroup G) :
    ∃ V : OpenSubgroup G, (K : Subgroup G) ≤ (V : Subgroup G) ∧
      (V : Subgroup G).map U.quotientProj.toMonoidHom =
        (K : Subgroup G).map U.quotientProj.toMonoidHom ∧
      U.quotientProj '' relativeCuspGenerators I V =
        U.quotientProj '' relativeCuspGenerators I K := by
  classical
  let : Fintype L := Fintype.ofFinite L
  let q := U.quotientProj
  let A : Set G := (q ⁻¹' (q '' (K : Set G))ᶜ)
  let B (i : L) : Set G :=
    (I i : Set G) ∩ q ⁻¹' (q '' ((K : Set G) ∩ (I i : Set G)))ᶜ
  have hA : IsCompact A := ((isClosed_discrete _).preimage q.continuous).isCompact
  have hB (i : L) : IsCompact (B i) :=
    ((I i).isClosed'.inter ((isClosed_discrete _).preimage q.continuous)).isCompact
  have hd : Disjoint (K : Set G) (A ∪ ⋃ i, B i) := by
    apply Set.disjoint_left.mpr
    intro x hx hbad
    rcases hbad with ha | hb
    · exact ha ⟨x, hx, rfl⟩
    · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hb
      exact hi.2 ⟨x, ⟨hx, hi.1⟩, rfl⟩
  obtain ⟨V, hKV, hV⟩ := exists_openSubgroup_overgroup_disjoint K
    (hA.union (isCompact_iUnion hB)) hd
  refine ⟨V, hKV, ?_, ?_⟩
  · apply le_antisymm ?_ (Subgroup.map_mono hKV)
    rintro _ ⟨x, hx, rfl⟩
    by_contra hn
    exact Set.disjoint_left.mp hV hx (Or.inl hn)
  · apply Set.Subset.antisymm ?_ ?_
    · rintro _ ⟨x, ⟨hx, i, hi⟩, rfl⟩
      have hgood : q x ∈ q '' ((K : Set G) ∩ (I i : Set G)) := by
        by_contra hn
        exact Set.disjoint_left.mp hV hx (Or.inr (Set.mem_iUnion.mpr ⟨i, hi, hn⟩))
      obtain ⟨y, hy, hq⟩ := hgood
      exact ⟨y, ⟨hy.1, i, hy.2⟩, hq⟩
    · rintro _ ⟨x, ⟨hx, i, hi⟩, rfl⟩
      exact ⟨x, ⟨hKV hx, i, hi⟩, rfl⟩

/-- Relative normal generation passes from all open overgroups to the
closed subgroup itself. This is the finite-quotient limit in Lemma 5.1. -/
theorem mem_relativeCuspNormalClosure_iff_forall_openOvergroup
    (I : L → ClosedSubgroup G) (K : ClosedSubgroup G) (z : G) :
    z ∈ relativeCuspNormalClosure I K ↔
      ∀ V : OpenSubgroup G, (K : Subgroup G) ≤ (V : Subgroup G) →
        z ∈ relativeCuspNormalClosure I V := by
  constructor
  · intro hz V hKV
    apply Subgroup.topologicalClosure_mono ?_ hz
    apply sup_le_sup (Subgroup.commutator_mono hKV hKV)
    apply Subgroup.normalClosure_mono
    rintro x ⟨hx, hi⟩
    exact ⟨hKV hx, hi⟩
  · intro h
    apply (mem_closed_iff_forall_openNormal_quotient
      (Subgroup.isClosed_topologicalClosure _)).mpr
    intro U
    obtain ⟨V, hKV, hV, hI⟩ := exists_openOvergroup_with_same_cusp_images I K U
    let q := U.quotientProj
    have hz : q z ∈ (relativeCuspNormalClosure I V).map q.toMonoidHom := ⟨z, h V hKV, rfl⟩
    have hmap : (relativeCuspNormalClosure I V).map q.toMonoidHom =
        (relativeCuspNormalClosure I K).map q.toMonoidHom := by
      rw [relativeCuspNormalClosure_map q U.quotientProj_surjective,
        relativeCuspNormalClosure_map q U.quotientProj_surjective, hV, hI]
    rw [hmap] at hz
    exact hz

private theorem le_total_in_finite_cyclic_pGroup
    {p : ℕ} [Fact p.Prime] {A : Type*} [Group A] [Finite A] [IsCyclic A]
    (hA : IsPGroup p A) (J K : Subgroup A) : J ≤ K ∨ K ≤ J := by
  obtain ⟨j, hj⟩ := IsPGroup.iff_card.mp (hA.to_subgroup J)
  obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp (hA.to_subgroup K)
  rcases le_total j k with h | h
  · left
    apply IsCyclic.subgroup_le_iff_card_dvd.mpr
    rw [hj, hk]
    exact pow_dvd_pow p h
  · right
    apply IsCyclic.subgroup_le_iff_card_dvd.mpr
    rw [hj, hk]
    exact pow_dvd_pow p h

omit [T2Space G] in
/-- The closed subgroups within one closed cyclic subgroup of a pro-`p`
group are linearly ordered. The finite cyclic quotients detect containment. -/
theorem le_total_closedSubgroups_of_le_closedZpowers
    {p : ℕ} [Fact p.Prime]
    (hG : HasOpenNormalBasisInClass (FiniteGroupClass.pGroup p) G)
    (x : G) (J K : ClosedSubgroup G)
    (hJ : (J : Subgroup G) ≤ (Subgroup.zpowers x).topologicalClosure)
    (hK : (K : Subgroup G) ≤ (Subgroup.zpowers x).topologicalClosure) :
    (J : Subgroup G) ≤ (K : Subgroup G) ∨ (K : Subgroup G) ≤ (J : Subgroup G) := by
  classical
  by_contra! h
  obtain ⟨a, ha, hak⟩ := Set.not_subset.mp h.1
  obtain ⟨b, hb, hbj⟩ := Set.not_subset.mp h.2
  obtain ⟨U, hU⟩ := not_forall.mp
    (mt (mem_closed_iff_forall_openNormal_quotient K.isClosed').mpr hak)
  obtain ⟨V, hV⟩ := not_forall.mp
    (mt (mem_closed_iff_forall_openNormal_quotient J.isClosed').mpr hbj)
  let W := openNormalSubgroup_inf U V
  let q := W.quotientProj
  have hKa : q a ∉ (K : Subgroup G).map q.toMonoidHom := by
    rintro ⟨y, hy, heq⟩
    change q y = q a at heq
    have hW : y⁻¹ * a ∈ (W : Subgroup G) := QuotientGroup.eq.mp heq
    exact hU ⟨y, hy, QuotientGroup.eq.mpr hW.1⟩
  have hJb : q b ∉ (J : Subgroup G).map q.toMonoidHom := by
    rintro ⟨y, hy, heq⟩
    change q y = q b at heq
    have hW : y⁻¹ * b ∈ (W : Subgroup G) := QuotientGroup.eq.mp heq
    exact hV ⟨y, hy, QuotientGroup.eq.mpr hW.2⟩
  let C := Subgroup.zpowers (q x)
  have hC : (Subgroup.zpowers x).topologicalClosure.map q.toMonoidHom = C := by
    rw [ContinuousMonoidHom.map_closure_zpowers]
    exact le_antisymm (C.topologicalClosure_minimal le_rfl (isClosed_discrete _))
      (Subgroup.le_topologicalClosure C)
  have hJq := Subgroup.map_mono (f := q.toMonoidHom) hJ
  have hKq := Subgroup.map_mono (f := q.toMonoidHom) hK
  rw [hC] at hJq hKq
  have hQ := (hG.quotient_mem (FiniteGroupClass.pGroup_formation p) W).2
  have htotal := le_total_in_finite_cyclic_pGroup (hQ.to_subgroup C)
    (((J : Subgroup G).map q.toMonoidHom).subgroupOf C)
    (((K : Subgroup G).map q.toMonoidHom).subgroupOf C)
  rcases htotal with hle | hle
  · exact hKa (hle (show (⟨q a, hJq ⟨a, ha, rfl⟩⟩ : C) ∈
      ((J : Subgroup G).map q.toMonoidHom).subgroupOf C from ⟨a, ha, rfl⟩))
  · exact hJb (hle (show (⟨q b, hKq ⟨b, hb, rfl⟩⟩ : C) ∈
      ((K : Subgroup G).map q.toMonoidHom).subgroupOf C from ⟨b, hb, rfl⟩))

omit [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] [Finite L] in
private theorem relativeCuspNormalClosure_le
    (I : L → ClosedSubgroup G) (K N : Subgroup G) [N.Normal]
    (hN : IsClosed (N : Set G)) (hcomm : ⁅K, K⁆ ≤ N)
    (hgen : relativeCuspGenerators I K ⊆ N) :
    relativeCuspNormalClosure I K ≤ N :=
  Subgroup.topologicalClosure_minimal _
    (sup_le hcomm (Subgroup.normalClosure_le_normal hgen)) hN

omit [T2Space G] [TotallyDisconnectedSpace G] in
private theorem comap_closedZpowers_le_open
    (z : G) (H : OpenSubgroup G)
    (hH : Subgroup.closedCommutator G ≤ (H : Subgroup G)) (hzH : z ∈ H) :
    (Subgroup.zpowers (TopologicalAbelianization.mk G z)).topologicalClosure.comap
      (TopologicalAbelianization.mk G) ≤ (H : Subgroup G) := by
  let f := TopologicalAbelianization.mkₜ G
  have hmap : (Subgroup.zpowers (f z)).topologicalClosure ≤ (H : Subgroup G).map f.toMonoidHom :=
    (Subgroup.zpowers (f z)).topologicalClosure_minimal
      (Subgroup.zpowers_le.mpr ⟨z, hzH, rfl⟩) (H.isClosed.isCompact.image f.continuous).isClosed
  intro x hx
  obtain ⟨y, hy, he⟩ := hmap hx
  have hk : y⁻¹ * x ∈ Subgroup.closedCommutator G := by
    apply TopologicalAbelianization.mk_eq_one_iff.mp
    change f.toMonoidHom (y⁻¹ * x) = 1
    rw [map_mul, map_inv, he, inv_mul_cancel]
  have hmem := H.mul_mem hy (hH hk)
  rwa [mul_inv_cancel_left] at hmem

omit [T2Space G] [TotallyDisconnectedSpace G] in
private theorem commutator_le_of_cyclic_image
    (K N : Subgroup G) [N.Normal]
    (x : G)
    (hmet : ∀ a ∈ Subgroup.closedCommutator G, ∀ b ∈ Subgroup.closedCommutator G,
      a * b = b * a)
    (hK : K.map (TopologicalAbelianization.mk G) ≤
      (Subgroup.zpowers (TopologicalAbelianization.mk G x)).topologicalClosure)
    (hN : IsClosed (N : Set G)) (hx : x ∈ N) :
    ⁅K, K⁆ ≤ N := by
  let f := TopologicalAbelianization.mkₜ G
  let q := QuotientGroup.mk' N
  let X := (Subgroup.zpowers x).topologicalClosure
  have hXN : X ≤ N := (Subgroup.zpowers x).topologicalClosure_minimal
    (Subgroup.zpowers_le.mpr hx) hN
  have hlift (a : G) (ha : a ∈ K) :
      ∃ b ∈ Subgroup.closedCommutator G, q a = q b := by
    have h := hK ⟨a, ha, rfl⟩
    change f a ∈ (Subgroup.zpowers (f x)).topologicalClosure at h
    rw [← ContinuousMonoidHom.map_closure_zpowers f x] at h
    obtain ⟨u, hu, hfu⟩ := h
    refine ⟨a * u⁻¹, ?_, ?_⟩
    · apply TopologicalAbelianization.mk_eq_one_iff.mp
      change f.toMonoidHom (a * u⁻¹) = 1
      rw [map_mul, map_inv, hfu]
      exact mul_inv_cancel (f a)
    · have hu1 : q u = 1 := (QuotientGroup.eq_one_iff u).mpr (hXN hu)
      rw [map_mul, map_inv, hu1, inv_one, mul_one]
  apply Subgroup.commutator_le.mpr
  intro a ha b hb
  obtain ⟨a', ha', hqa⟩ := hlift a ha
  obtain ⟨b', hb', hqb⟩ := hlift b hb
  apply (QuotientGroup.eq_one_iff ⁅a, b⁆).mp
  change q ⁅a, b⁆ = 1
  rw [map_commutatorElement, hqa, hqb, ← map_commutatorElement,
    commutatorElement_eq_one_iff_mul_comm.mpr (hmet a' ha' b' hb'), map_one]

/-- Lemma 5.1, including nonvanishing in the abelianization and uniqueness
of the boundary label and its lift. Metabelianity is expressed by
commutativity of the closed commutator subgroup. -/
theorem abelianCoverTests_iff_unique_cuspNormalGenerator
    {p : ℕ} [Fact p.Prime]
    (hG : HasOpenNormalBasisInClass (FiniteGroupClass.pGroup p) G)
    (I : L → ClosedSubgroup G)
    (hmet : ∀ a ∈ Subgroup.closedCommutator G, ∀ b ∈ Subgroup.closedCommutator G,
      a * b = b * a)
    (hinj : ∀ i, Set.InjOn (TopologicalAbelianization.mk G) (I i : Set G))
    (hsep : Pairwise fun i j =>
      Disjoint ((I i : Subgroup G).map (TopologicalAbelianization.mk G))
        ((I j : Subgroup G).map (TopologicalAbelianization.mk G)))
    (z : G) (hz : z ≠ 1) :
    (∀ H : OpenSubgroup G, Subgroup.closedCommutator G ≤ (H : Subgroup G) → z ∈ H →
      z ∈ relativeCuspNormalClosure I H) ↔
    TopologicalAbelianization.mk G z ≠ 1 ∧
      ∃! ix : L × G, ix.2 ∈ I ix.1 ∧
        TopologicalAbelianization.mk G ix.2 = TopologicalAbelianization.mk G z ∧
        z ∈ (Subgroup.normalClosure ({ix.2} : Set G)).topologicalClosure := by
  let f := TopologicalAbelianization.mkₜ G
  let C := (Subgroup.zpowers (f z)).topologicalClosure
  let K : ClosedSubgroup G :=
    ⟨C.comap f.toMonoidHom, (Subgroup.isClosed_topologicalClosure _).preimage f.continuous⟩
  have hzK : z ∈ K := Subgroup.le_topologicalClosure _ (Subgroup.mem_zpowers _)
  have hkerK : Subgroup.closedCommutator G ≤ (K : Subgroup G) := by
    intro a ha
    change f a ∈ C
    have h : f a = 1 := TopologicalAbelianization.mk_eq_one_iff.mpr ha
    rw [h]
    exact C.one_mem
  constructor
  · intro h
    have hK := (mem_relativeCuspNormalClosure_iff_forall_openOvergroup I K z).mpr
      (fun H hKH => h H (hkerK.trans hKH) (hKH hzK))
    have hzab : f z ≠ 1 := by
      intro he
      have hKD : (K : Subgroup G) ≤ Subgroup.closedCommutator G := by
        intro a ha
        apply TopologicalAbelianization.mk_eq_one_iff.mp
        change f a ∈ (Subgroup.zpowers (f z)).topologicalClosure at ha
        have hb : (Subgroup.zpowers (f z)).topologicalClosure ≤ ⊥ := by
          apply Subgroup.topologicalClosure_minimal
          · apply Subgroup.zpowers_le.mpr
            rw [he]
            exact Subgroup.one_mem _
          · exact isClosed_singleton
        exact hb ha
      have hbot : relativeCuspNormalClosure I K ≤ ⊥ := by
        apply relativeCuspNormalClosure_le I _ _ isClosed_singleton
        · apply Subgroup.commutator_le.mpr
          intro a ha b hb
          exact Subgroup.mem_bot.mpr
            (commutatorElement_eq_one_iff_mul_comm.mpr (hmet a (hKD ha) b (hKD hb)))
        · rintro a ⟨ha, i, hai⟩
          apply Subgroup.mem_bot.mpr (hinj i hai ((I i).one_mem) ?_)
          exact (TopologicalAbelianization.mk_eq_one_iff.mpr (hKD ha)).trans (map_one _).symm
      exact hz (hbot hK)
    have hAnormal (A : Subgroup (TopologicalAbelianization G))
        (hA : IsClosed (A : Set (TopologicalAbelianization G)))
        (hgen : ∀ a ∈ relativeCuspGenerators I K, f a ∈ A) : f z ∈ A := by
      apply (relativeCuspNormalClosure_le I (K : Subgroup G) (A.comap f.toMonoidHom)
        (hA.preimage f.continuous) ?_ hgen) hK
      apply Subgroup.commutator_le.mpr
      intro a _ b _
      change f.toMonoidHom ⁅a, b⁆ ∈ A
      rw [map_commutatorElement, commutatorElement_eq_one_iff_mul_comm.mpr (mul_comm _ _)]
      exact A.one_mem
    let A (i : L) : ClosedSubgroup (TopologicalAbelianization G) :=
      ⟨((K : Subgroup G) ⊓ (I i : Subgroup G)).map f.toMonoidHom,
        ((K.isClosed'.inter (I i).isClosed').isCompact.image f.continuous).isClosed⟩
    have hAC (i : L) : (A i : Subgroup (TopologicalAbelianization G)) ≤ C := by
      rintro _ ⟨a, ha, rfl⟩
      exact ha.1
    have hAI (i : L) :
        (A i : Subgroup (TopologicalAbelianization G)) ≤ (I i : Subgroup G).map f.toMonoidHom :=
      Subgroup.map_mono inf_le_right
    have hex : ∃ j, (A j : Subgroup (TopologicalAbelianization G)) ≠ ⊥ := by
      by_contra! hn
      apply hzab
      apply hAnormal ⊥ isClosed_singleton
      rintro a ⟨ha, i, hai⟩
      have ham : f a ∈ A i := ⟨a, ⟨ha, hai⟩, rfl⟩
      change f a ∈ (A i : Subgroup (TopologicalAbelianization G)) at ham
      rwa [hn i] at ham
    obtain ⟨j, hj⟩ := hex
    have hjbot (i : L) (hij : i ≠ j) :
        (A i : Subgroup (TopologicalAbelianization G)) = ⊥ := by
      let : TotallyDisconnectedSpace (TopologicalAbelianization G) :=
        ProCGroups.totallyDisconnectedSpace_quotient_closedNormal _
          (Subgroup.isClosed_closedCommutator G)
      have hab := abelianization_hasPGroupOpenNormalBasis G p hG
      have hd := (hsep hij).mono (hAI i) (hAI j)
      rcases le_total_closedSubgroups_of_le_closedZpowers hab (f z) (A i) (A j)
          (hAC i) (hAC j) with hle | hle
      · exact (le_bot_iff.mp (le_trans (le_inf le_rfl hle) hd.le_bot))
      · exact (hj (le_bot_iff.mp (le_trans (le_inf hle le_rfl) hd.le_bot))).elim
    have hzA := hAnormal (A j) (A j).isClosed' (by
      rintro a ⟨ha, i, hai⟩
      have ham : f a ∈ A i := ⟨a, ⟨ha, hai⟩, rfl⟩
      by_cases h : i = j
      · exact h ▸ ham
      · change f a ∈ (A i : Subgroup (TopologicalAbelianization G)) at ham
        rw [hjbot i h] at ham
        have he : f a = 1 := Subgroup.mem_bot.mp ham
        rw [he]
        exact (A j).one_mem)
    obtain ⟨x, hx, hfx⟩ := hzA
    change f x = f z at hfx
    let N := (Subgroup.normalClosure ({x} : Set G)).topologicalClosure
    have hNclosed : IsClosed (N : Set G) := Subgroup.isClosed_topologicalClosure _
    let : N.Normal := Subgroup.is_normal_topologicalClosure _
    have hxN : x ∈ N := Subgroup.le_topologicalClosure _
      (Subgroup.subset_normalClosure (Set.mem_singleton x))
    have hzN : z ∈ N := by
      apply (relativeCuspNormalClosure_le I (K : Subgroup G) N hNclosed ?_ ?_) hK
      · apply commutator_le_of_cyclic_image (K : Subgroup G) N x hmet ?_ hNclosed hxN
        change (K : Subgroup G).map f.toMonoidHom ≤
          (Subgroup.zpowers (f x)).topologicalClosure
        rw [hfx]
        rintro _ ⟨a, ha, rfl⟩
        exact ha
      · rintro a ⟨ha, i, hai⟩
        by_cases h : i = j
        · subst i
          let X := (Subgroup.zpowers x).topologicalClosure
          have hXI : X ≤ (I j : Subgroup G) := (Subgroup.zpowers x).topologicalClosure_minimal
            (Subgroup.zpowers_le.mpr hx.2) (I j).isClosed'
          have hX : X.map f.toMonoidHom = C := by
            rw [ContinuousMonoidHom.map_closure_zpowers, hfx]
          have ham : f a ∈ X.map f.toMonoidHom := by rw [hX]; exact ha
          obtain ⟨b, hb, he⟩ := ham
          have hba := hinj j (hXI hb) hai he
          exact hba ▸ (Subgroup.topologicalClosure_minimal _ (Subgroup.zpowers_le.mpr hxN)
            hNclosed hb)
        · have ham : f a ∈ (A i : Subgroup (TopologicalAbelianization G)) :=
            ⟨a, ⟨ha, hai⟩, rfl⟩
          rw [hjbot i h] at ham
          have he : f a = 1 := Subgroup.mem_bot.mp ham
          have ha1 := hinj i hai (I i).one_mem (he.trans (map_one _).symm)
          exact ha1.symm ▸ N.one_mem
    refine ⟨hzab, ⟨(j, x), ⟨hx.2, hfx, hzN⟩, ?_⟩⟩
    rintro ⟨i, y⟩ ⟨hyI, hfy, _⟩
    have hji : i = j := by
      by_contra h
      have haJ : f z ∈ (I j : Subgroup G).map f.toMonoidHom := ⟨x, hx.2, hfx⟩
      have haI : f z ∈ (I i : Subgroup G).map f.toMonoidHom := ⟨y, hyI, hfy⟩
      exact hzab ((hsep h).le_bot ⟨haI, haJ⟩)
    subst i
    exact Prod.ext rfl (hinj j hyI hx.2 (hfy.trans hfx.symm))
  · rintro ⟨_, ⟨⟨j, x⟩, ⟨hx, hfx, hxgen⟩, _⟩⟩ H hH hzH
    change f x = f z at hfx
    have hxK : x ∈ K := by
      change f x ∈ C
      rw [hfx]
      exact hzK
    have hxH : x ∈ H := comap_closedZpowers_le_open z H hH hzH hxK
    apply Subgroup.topologicalClosure_mono ?_ hxgen
    apply le_trans ?_ le_sup_right
    apply Subgroup.normalClosure_mono
    intro a ha
    obtain rfl := Set.mem_singleton_iff.mp ha
    exact ⟨hxH, j, hx⟩

end AnabelianGeometry.CuspidalInertia

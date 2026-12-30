module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Mathlib.GroupTheory.FiniteAbelian.Basic
public import Nyll.AnabelianGeometry.CuspidalInertia.ProcyclicKernelConjugacy
public import Nyll.ProCGroups.Abelian.AbelianProPModule
public import Nyll.ProCGroups.Abelian.TopologicalAbelianization
public import Nyll.ProCGroups.Completion.PadicPowerRange
public import Nyll.ProCGroups.FiniteGeneration.Basic
public import Nyll.ProCGroups.FiniteGroups.StandardClasses
public import Nyll.ProCGroups.ProC.OpenNormalSubgroups.ProCGroup
public import Nyll.ProCGroups.Profinite.OpenSubgroups

/-! # The cofinal prime-power cusp covers in Proposition 5.4

The subgroups above (C + p^n A) in the proof of Proposition 5.4 of
Naganori Yamaguchi, *Metabelian geometry over hyperbolic curves*.
-/

@[expose] public section

open ProCGroups ProCGroups.Abelian ProCGroups.Completion ProCGroups.FiniteGeneration ProCGroups.ProC

namespace AnabelianGeometry.CuspidalInertia

/-- A finite p-adic generating set generates the corresponding compact
pro-p abelian group topologically. -/
theorem topologicallyFinitelyGenerated_of_finite_padicModule
    {A : Type*} [CommGroup A] [TopologicalSpace A] [IsTopologicalGroup A]
    [CompactSpace A] [T2Space A] [TotallyDisconnectedSpace A]
    (p : ℕ) [Fact p.Prime] (hA : HasOpenNormalBasisInClass (FiniteGroupClass.pGroup p) A) :
    let : Module ℤ_[p] (Additive A) := abelianProPModule p hA
    Module.Finite ℤ_[p] (Additive A) → TopologicallyFinitelyGenerated A := by
  classical
  intro hmod hfin
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := ℤ_[p]) (M := Additive A)
  let S := s.image Additive.toMul
  let D := (Subgroup.closure (S : Set A)).topologicalClosure
  let D' : Submodule ℤ_[p] (Additive A) :=
    { D.toAddSubgroup with
      smul_mem' := fun c a ha => by
        have hclosure : (Subgroup.zpowers a.toMul).topologicalClosure ≤ D :=
          Subgroup.topologicalClosure_minimal _ (Subgroup.zpowers_le.mpr ha)
            (Subgroup.isClosed_topologicalClosure _)
        change padicPowerHom p hA a.toMul (Multiplicative.ofAdd c) ∈ D
        apply hclosure
        rw [← padicPowerHom_range_eq_closure_zpowers p hA a.toMul]
        exact ⟨_, rfl⟩ }
  have hsD : Submodule.span ℤ_[p] (s : Set (Additive A)) ≤ D' := by
    apply Submodule.span_le.mpr
    intro a ha
    have hmem : a.toMul ∈ (S : Set A) := Finset.mem_image.mpr ⟨a, ha, rfl⟩
    change a.toMul ∈ D
    exact Subgroup.le_topologicalClosure _ (Subgroup.subset_closure hmem)
  rw [hs] at hsD
  refine ⟨S, ?_⟩
  change D = ⊤
  apply top_unique
  intro a _
  exact hsD (show Additive.ofMul a ∈ (⊤ : Submodule ℤ_[p] (Additive A)) from trivial)

/-- Positive powers have open image in a compact topologically finitely
generated abelian group. The corresponding Hausdorff quotient is finite
because its dense finitely generated subgroup has finite exponent. -/
theorem isOpen_powRange_of_topologicallyFinitelyGenerated
    {A : Type*} [CommGroup A] [TopologicalSpace A] [IsTopologicalGroup A]
    [CompactSpace A] [T2Space A] (hA : TopologicallyFinitelyGenerated A)
    (m : ℕ) (hm : 0 < m) : IsOpen ((powMonoidHom (α := A) m).range : Set A) := by
  let N := (powMonoidHom (α := A) m).range
  have hclosed : IsClosed (N : Set A) :=
    (show Continuous (fun a : A => a ^ m) from continuous_id.pow m).isClosedMap.isClosed_range
  let : IsClosed (N : Set A) := hclosed
  let B := A ⧸ N
  let q : A →ₜ* B := ⟨QuotientGroup.mk' N, QuotientGroup.continuous_mk⟩
  have hkill (x : B) : x ^ m = 1 := by
    obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective N x
    rw [← map_pow]
    exact (QuotientGroup.eq_one_iff _).mpr ⟨a, rfl⟩
  obtain ⟨s, hs⟩ := topologicallyFinitelyGenerated_of_continuousSurjective q
    (QuotientGroup.mk'_surjective N) hA
  let D := Subgroup.closure (s : Set B)
  let : Group.FG D := (Group.fg_iff_subgroup_fg D).mpr
    ((Subgroup.fg_iff D).mpr ⟨(s : Set B), rfl, s.finite_toSet⟩)
  let : Finite D := CommGroup.finite_of_fg_isMulTorsion D
    (fun x => isOfFinOrder_iff_pow_eq_one.mpr ⟨m, hm, Subtype.ext (hkill x.val)⟩)
  have hfin : (D : Set B).Finite := Set.finite_coe_iff.mp inferInstance
  have hclosedD : IsClosed (D : Set B) := hfin.isClosed
  have hDtop : D = ⊤ := by
    change D.topologicalClosure = ⊤ at hs
    apply top_unique
    exact hs ▸ (D.topologicalClosure_minimal le_rfl hclosedD)
  have hB : Finite B := Set.finite_univ_iff.mp (by
    rw [hDtop, Subgroup.coe_top] at hfin
    exact hfin)
  exact subgroup_isOpen_iff_isClosed_finite_quotient.mpr ⟨hclosed, hB⟩

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable [CompactSpace G]
variable {p : ℕ} [Fact p.Prime]

/-- The closed cyclic line plus the power subgroup in the abelianization. -/
def cuspPowerCoverAbelian
    (hA : TopologicallyFinitelyGenerated (TopologicalAbelianization G))
    (C : ClosedSubgroup (TopologicalAbelianization G)) (n : ℕ) :
    OpenSubgroup (TopologicalAbelianization G) := by
  let A := TopologicalAbelianization G
  let B : Subgroup A := (powMonoidHom (α := A) (p ^ n)).range
  let U : Subgroup A := (C : Subgroup A) ⊔ B
  have hB : IsOpen (B : Set A) :=
    isOpen_powRange_of_topologicallyFinitelyGenerated hA (p ^ n)
      (pow_pos (Fact.out : p.Prime).pos n)
  have hBU : B ≤ U := le_sup_right
  exact ⟨U, Subgroup.isOpen_mono hBU hB⟩

/-- The actual open subgroup above the closed cyclic line of the original
abelian class plus the subgroup of all (p^n)-powers. -/
def cuspPowerCover
    (hA : TopologicallyFinitelyGenerated (TopologicalAbelianization G))
    (C : ClosedSubgroup (TopologicalAbelianization G)) (n : ℕ) : OpenSubgroup G :=
  (cuspPowerCoverAbelian (p := p) hA C n).comap (TopologicalAbelianization.mk G)
    (TopologicalAbelianization.mkₜ G).continuous

/-- An automorphism preserving the closed line preserves every power cover. -/
theorem cuspPowerCover_map_eq
    (hA : TopologicallyFinitelyGenerated (TopologicalAbelianization G))
    (C : ClosedSubgroup (TopologicalAbelianization G))
    (e : G ≃ₜ* G)
    (hC : (C : Subgroup (TopologicalAbelianization G)).map
      (TopologicalAbelianization.congr e).toMonoidHom = (C : Subgroup _))
    (n : ℕ) :
    (cuspPowerCover (p := p) hA C n : Subgroup G).map e.toMonoidHom =
      (cuspPowerCover (p := p) hA C n : Subgroup G) := by
  let A := TopologicalAbelianization G
  let F := TopologicalAbelianization.congr e
  let m := TopologicalAbelianization.mk G
  let P := (powMonoidHom (α := A) (p ^ n)).range
  let U := (C : Subgroup A) ⊔ P
  have hP : P.map F.toMonoidHom = P := by
    ext x
    constructor
    · rintro ⟨_, ⟨a, rfl⟩, rfl⟩
      exact ⟨F a, (map_pow F a (p ^ n)).symm⟩
    · rintro ⟨a, rfl⟩
      exact ⟨F.symm a ^ (p ^ n), ⟨F.symm a, rfl⟩,
        (map_pow F _ _).trans (congrArg (fun b : A => b ^ (p ^ n)) (F.apply_symm_apply a))⟩
  have hU : U.map F.toMonoidHom = U := by
    change ((C : Subgroup A) ⊔ P).map F.toMonoidHom = (C : Subgroup A) ⊔ P
    rw [Subgroup.map_sup, hC, hP]
  change (U.comap m).map e.toMonoidHom = U.comap m
  ext x
  change (∃ g, m g ∈ U ∧ e g = x) ↔ m x ∈ U
  constructor
  · rintro ⟨g, hg, rfl⟩
    rw [← TopologicalAbelianization.congr_apply_mk e, ← hU]
    exact ⟨m g, hg, rfl⟩
  · intro hx
    refine ⟨e.symm x, ?_, e.apply_symm_apply x⟩
    have heq : F (m (e.symm x)) = m x :=
      (TopologicalAbelianization.congr_apply_mk e (e.symm x)).trans
        (congrArg m (e.apply_symm_apply x))
    obtain ⟨a, ha, ha'⟩ := hU.symm ▸ hx
    exact (F.injective (ha'.trans heq.symm)) ▸ ha

/-- These covers are cofinal among the open overgroups of the inverse image
of the closed cyclic line in the original abelianization. -/
theorem exists_cuspPowerCover_le_open
    (hA : TopologicallyFinitelyGenerated (TopologicalAbelianization G))
    (hP : HasOpenNormalBasisInClass (FiniteGroupClass.pGroup p) (TopologicalAbelianization G))
    (C : ClosedSubgroup (TopologicalAbelianization G)) (V : OpenSubgroup G)
    (hV : (C : Subgroup (TopologicalAbelianization G)).comap (TopologicalAbelianization.mk G) ≤
      (V : Subgroup G)) :
    ∃ n, (cuspPowerCover (p := p) hA C n : Subgroup G) ≤ (V : Subgroup G) := by
  let f := TopologicalAbelianization.mkₜ G
  let W := (V : Subgroup G).map f.toMonoidHom
  have hopen : IsOpen (W : Set (TopologicalAbelianization G)) :=
    QuotientGroup.isOpenMap_coe _ V.isOpen'
  have hC : (C : Subgroup (TopologicalAbelianization G)) ≤ W := by
    intro x hx
    obtain ⟨y, rfl⟩ := TopologicalAbelianization.surjective_mk G x
    exact ⟨y, hV hx, rfl⟩
  obtain ⟨U, hU⟩ := hP.exists_openNormalSubgroupInClass_sub_open_nhds_of_one hopen W.one_mem
  let : Finite (TopologicalAbelianization G ⧸ (U.val : Subgroup _)) := U.property.1
  obtain ⟨n, hn⟩ := IsPGroup.iff_card.mp U.property.2
  have hx : (powMonoidHom (p ^ n)).range ≤ W := by
    rintro _ ⟨x, rfl⟩
    apply hU
    let q := QuotientGroup.mk' (U.val : Subgroup (TopologicalAbelianization G))
    change x ^ (p ^ n) ∈ (U.val : Subgroup (TopologicalAbelianization G))
    apply (QuotientGroup.eq_one_iff _).mp
    change q (x ^ (p ^ n)) = 1
    rw [map_pow, ← hn]
    exact pow_card_eq_one'
  have hker : f.toMonoidHom.ker ≤ (V : Subgroup G) := by
    intro x hx
    apply hV
    change f.toMonoidHom x ∈ (C : Subgroup _)
    rw [show f.toMonoidHom x = 1 from hx]
    exact C.one_mem
  refine ⟨n, ?_⟩
  change ((C : Subgroup (TopologicalAbelianization G)) ⊔
    (powMonoidHom (p ^ n)).range).comap f.toMonoidHom ≤ (V : Subgroup G)
  exact (Subgroup.comap_mono (sup_le hC hx)).trans (Subgroup.comap_map_eq_self hker).le

/-- The abelian stages of the power tower have the original restriction direction. -/
theorem cuspPowerCoverAbelian_antitone
    (hA : TopologicallyFinitelyGenerated (TopologicalAbelianization G))
    (C : ClosedSubgroup (TopologicalAbelianization G)) :
    Antitone (cuspPowerCoverAbelian (p := p) hA C) := by
  intro n m h
  let A := TopologicalAbelianization G
  have hpow :
      (powMonoidHom (α := A) (p ^ m)).range ≤ (powMonoidHom (α := A) (p ^ n)).range := by
    rintro _ ⟨x, rfl⟩
    refine ⟨x ^ (p ^ (m - n)), ?_⟩
    change (x ^ (p ^ (m - n))) ^ (p ^ n) = x ^ (p ^ m)
    rw [← pow_mul, ← pow_add, Nat.sub_add_cancel h]
  exact sup_le_sup_left hpow (C : Subgroup A)

/-- The stages of the geometric tower have the original restriction direction. -/
theorem cuspPowerCover_antitone
    (hA : TopologicallyFinitelyGenerated (TopologicalAbelianization G))
    (C : ClosedSubgroup (TopologicalAbelianization G)) :
    Antitone fun n => (cuspPowerCover (p := p) hA C n : Subgroup G) :=
  fun _ _ h => Subgroup.comap_mono (cuspPowerCoverAbelian_antitone hA C h)

open scoped commutatorElement

/-- Equality of the original abelian classes on the specific prime-power
tower of Proposition 5.4 suffices for geometric commutator conjugacy. -/
theorem exists_commutator_conjugacy_of_eq_on_cuspPowerCovers
    [T2Space G] [TotallyDisconnectedSpace G]
    (hA : TopologicallyFinitelyGenerated (TopologicalAbelianization G))
    (hP : HasOpenNormalBasisInClass (FiniteGroupClass.pGroup p) (TopologicalAbelianization G))
    (hmet : ∀ a ∈ Subgroup.closedCommutator G, ∀ b ∈ Subgroup.closedCommutator G,
      a * b = b * a)
    (y z : G) (hz : TopologicalAbelianization.mk G z = TopologicalAbelianization.mk G y) :
    let C : ClosedSubgroup (TopologicalAbelianization G) :=
      ⟨(Subgroup.zpowers (TopologicalAbelianization.mk G y)).topologicalClosure,
        Subgroup.isClosed_topologicalClosure _⟩
    let H := cuspPowerCover (p := p) hA C
    (∀ n, z * y⁻¹ ∈ ⁅(H n : Subgroup G), (H n : Subgroup G)⁆.topologicalClosure) →
      ∃ a ∈ Subgroup.closedCommutator G, z = a * y * a⁻¹ := by
  intro C H hclasses
  apply exists_commutator_conjugacy_of_eq_on_cofinal_abelianCovers hmet y z hz H ?_ hclasses
  exact fun V hV => exists_cuspPowerCover_le_open hA hP C V hV

end AnabelianGeometry.CuspidalInertia

module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Mathlib.GroupTheory.DoubleCoset
public import Nyll.AnabelianGeometry.CuspidalInertia.CuspPowerCovers
public import Nyll.EtaleFundamentalGroups.Inertia.RetainedCoverDoubleCosets

/-! # The fibers of a cusp on the abelian covers of Proposition 5.4 -/

@[expose] public section

open ProCGroups ProCGroups.Abelian ProCGroups.FiniteGeneration ProCGroups.ProC
open scoped commutatorElement

namespace AnabelianGeometry.CuspidalInertia

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- The double-coset labels of the cusps above one cusp in an abelian
cover are the quotient of the abelianization by the covering subgroup
and the image of inertia. -/
noncomputable def abelianCoverCuspFiberEquiv
    (U : Subgroup (TopologicalAbelianization G)) (I : Subgroup G) :
    DoubleCoset.Quotient ((U.comap (TopologicalAbelianization.mk G)) : Set G) (I : Set G) ≃
      TopologicalAbelianization G ⧸ (U ⊔ I.map (TopologicalAbelianization.mk G)) := by
  let f := TopologicalAbelianization.mk G
  let H := U.comap f
  let q := (QuotientGroup.mk' (U ⊔ I.map f)).comp f
  have hrel (a b : G) :
      DoubleCoset.mk H I a = DoubleCoset.mk H I b ↔ q a = q b := by
    rw [DoubleCoset.eq]
    constructor
    · rintro ⟨h, hh, i, hi, rfl⟩
      have hU : U ≤ U ⊔ I.map f := le_sup_left
      have hI : I.map f ≤ U ⊔ I.map f := le_sup_right
      have hq : q h = 1 := (QuotientGroup.eq_one_iff _).mpr (hU hh)
      have iq : q i = 1 := (QuotientGroup.eq_one_iff _).mpr (hI ⟨i, hi, rfl⟩)
      rw [map_mul, map_mul, hq, iq, one_mul, mul_one]
    · intro hab
      have hd : f (a⁻¹ * b) ∈ U ⊔ I.map f := by
        apply (QuotientGroup.eq_one_iff _).mp
        change q (a⁻¹ * b) = 1
        rw [map_mul, map_inv, hab, inv_mul_cancel]
      obtain ⟨v, hv, _, ⟨i, hi, rfl⟩, hvi⟩ := Subgroup.mem_sup_of_normal_left.mp hd
      have hh : a * (a⁻¹ * b * i⁻¹) * a⁻¹ ∈ H := by
        apply (inferInstance : H.Normal).conj_mem
        change f (a⁻¹ * b * i⁻¹) ∈ U
        rw [map_mul, map_inv, ← hvi, mul_inv_cancel_right]
        exact hv
      exact ⟨_, hh, i, hi, by group⟩
  let liftQ : DoubleCoset.Quotient (H : Set G) (I : Set G) → _ :=
    Quotient.lift q fun a b hab => (hrel a b).mp (Quotient.sound hab)
  refine Equiv.ofBijective liftQ ⟨?_, ?_⟩
  · intro a b hab
    revert hab
    refine Quotient.inductionOn₂ a b ?_
    intro a b hab
    exact (hrel a b).mpr hab
  · intro b
    obtain ⟨a, rfl⟩ := ((QuotientGroup.mk'_surjective _).comp
      (TopologicalAbelianization.surjective_mk G) : Function.Surjective q) b
    exact ⟨DoubleCoset.mk H I a, rfl⟩

@[simp] theorem abelianCoverCuspFiberEquiv_mk
    (U : Subgroup (TopologicalAbelianization G)) (I : Subgroup G) (g : G) :
    abelianCoverCuspFiberEquiv U I (DoubleCoset.mk (U.comap (TopologicalAbelianization.mk G)) I g) =
      QuotientGroup.mk' (U ⊔ I.map (TopologicalAbelianization.mk G))
        (TopologicalAbelianization.mk G g) := rfl

/-- For the power covers above the class of the chosen cusp generator,
the labels use only the full inertia line and the power subgroup. -/
noncomputable def cuspPowerCoverFiberEquiv
    [CompactSpace G] {p : ℕ} [Fact p.Prime]
    (hA : TopologicallyFinitelyGenerated (TopologicalAbelianization G))
    (C : ClosedSubgroup (TopologicalAbelianization G)) (I : Subgroup G)
    (hC : (C : Subgroup _) ≤ I.map (TopologicalAbelianization.mk G)) (n : ℕ) :
    DoubleCoset.Quotient ((cuspPowerCover (p := p) hA C n : Subgroup G) : Set G) (I : Set G) ≃
      TopologicalAbelianization G ⧸
        (I.map (TopologicalAbelianization.mk G) ⊔
          (powMonoidHom (α := TopologicalAbelianization G) (p ^ n)).range) := by
  let A := TopologicalAbelianization G
  let R := (powMonoidHom (α := A) (p ^ n)).range
  let J := I.map (TopologicalAbelianization.mk G)
  let U : Subgroup A := (C : Subgroup A) ⊔ R
  have h : U ⊔ J = J ⊔ R := by
    change ((C : Subgroup A) ⊔ R) ⊔ J = J ⊔ R
    rw [sup_right_comm, sup_eq_right.mpr hC]
  exact (abelianCoverCuspFiberEquiv U I).trans
    (QuotientGroup.quotientMulEquivOfEq h).toEquiv

@[simp] theorem cuspPowerCoverFiberEquiv_mk
    [CompactSpace G] {p : ℕ} [Fact p.Prime]
    (hA : TopologicallyFinitelyGenerated (TopologicalAbelianization G))
    (C : ClosedSubgroup (TopologicalAbelianization G)) (I : Subgroup G)
    (hC : (C : Subgroup _) ≤ I.map (TopologicalAbelianization.mk G)) (n : ℕ) (g : G) :
    cuspPowerCoverFiberEquiv (p := p) hA C I hC n
        (DoubleCoset.mk (cuspPowerCover (p := p) hA C n) I g) =
      QuotientGroup.mk' _ (TopologicalAbelianization.mk G g) := rfl

/-- Killing the inertia line and the powers in either order gives the
same finite-stage quotient of the geometric abelianization. -/
noncomputable def cuspLinePowerQuotientEquiv {A : Type*} [CommGroup A]
    (J : Subgroup A) (m : ℕ) :
    A ⧸ (J ⊔ (powMonoidHom (α := A) m).range) ≃*
      (A ⧸ J) ⧸ (powMonoidHom (α := A ⧸ J) m).range := by
  let q := QuotientGroup.mk' J
  let P := (powMonoidHom (α := A) m).range
  let P' := (powMonoidHom (α := A ⧸ J) m).range
  let r := (QuotientGroup.mk' P').comp q
  have hq := QuotientGroup.mk'_surjective J
  have hp : P.map q = P' := by
    ext y
    constructor
    · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
      exact ⟨q x, (map_pow q x m).symm⟩
    · rintro ⟨y, rfl⟩
      obtain ⟨x, rfl⟩ := hq y
      exact ⟨x ^ m, ⟨x, rfl⟩, map_pow q x m⟩
  have hker : r.ker = J ⊔ P := by
    change ((QuotientGroup.mk' P').comp q).ker = _
    rw [← MonoidHom.comap_ker, QuotientGroup.ker_mk', ← hp, Subgroup.comap_map_eq,
      QuotientGroup.ker_mk', sup_comm]
  exact (QuotientGroup.quotientMulEquivOfEq hker.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective r ((QuotientGroup.mk'_surjective P').comp hq))

@[simp] theorem cuspLinePowerQuotientEquiv_mk {A : Type*} [CommGroup A]
    (J : Subgroup A) (m : ℕ) (x : A) :
    cuspLinePowerQuotientEquiv J m (QuotientGroup.mk' _ x) =
      QuotientGroup.mk' _ (QuotientGroup.mk' J x) := rfl

/-- The abelianization class of a conjugate at a cusp of a normal cover
depends only on its double-coset label. -/
def abelianCoverCuspClass (H I : Subgroup G) [hH : H.Normal]
    (x : G) (hx : x ∈ H) (hcentral : ∀ i ∈ I, Commute i x) :
    DoubleCoset.Quotient (H : Set G) (I : Set G) → TopologicalAbelianization H :=
  Quotient.lift (fun g => TopologicalAbelianization.mk H
    ⟨g * x * g⁻¹, hH.conj_mem x hx g⟩) (by
      intro g g' hgg'
      obtain ⟨h, hh, i, hi, rfl⟩ := DoubleCoset.rel_iff.mp hgg'
      let a : H := ⟨h, hh⟩
      let y : H := ⟨g * x * g⁻¹, hH.conj_mem x hx g⟩
      have heq : (⟨(h * g * i) * x * (h * g * i)⁻¹,
          hH.conj_mem x hx (h * g * i)⟩ : H) = a * y * a⁻¹ := by
        apply Subtype.ext
        change (h * g * i) * x * (h * g * i)⁻¹ = h * (g * x * g⁻¹) * h⁻¹
        calc
          _ = h * (g * (i * x * i⁻¹) * g⁻¹) * h⁻¹ := by group
          _ = _ := by rw [(hcentral i hi).eq, mul_inv_cancel_right]
      change TopologicalAbelianization.mk H y = TopologicalAbelianization.mk H _
      rw [heq, map_mul, map_mul, map_inv, mul_comm (TopologicalAbelianization.mk H a),
        mul_inv_cancel_right])

/-- Passing to a coarser double-coset label preserves the representative. -/
def abelianCoverCuspFiberRestriction {H K I : Subgroup G} (hHK : H ≤ K) :
    DoubleCoset.Quotient (H : Set G) (I : Set G) → DoubleCoset.Quotient (K : Set G) (I : Set G) :=
  Quotient.lift (DoubleCoset.mk K I) (by
    intro a b hab
    obtain ⟨h, hh, i, hi, hbi⟩ := DoubleCoset.rel_iff.mp hab
    exact DoubleCoset.eq.mpr ⟨h, hHK hh, i, hi, hbi⟩)

/-- The cover inclusion sends the class at a lift to the class at the
restricted lift. -/
theorem abelianCoverCuspClass_restriction {H K I : Subgroup G} [H.Normal] [K.Normal]
    (hHK : H ≤ K) (x : G) (hx : x ∈ H) (hcentral : ∀ i ∈ I, Commute i x)
    (t : DoubleCoset.Quotient (H : Set G) (I : Set G)) :
    TopologicalAbelianization.map
      (⟨Subgroup.inclusion hHK, continuous_subtypeVal.subtype_mk _⟩ : H →ₜ* K)
      (abelianCoverCuspClass H I x hx hcentral t) =
        abelianCoverCuspClass K I x (hHK hx) hcentral (abelianCoverCuspFiberRestriction hHK t) := by
  refine Quotient.inductionOn t ?_
  intro g
  exact TopologicalAbelianization.map_apply_mk _ _

/-- Arithmetic conjugation transports the class at a cusp to the class at
the marked double coset, with the inertia parameter transported by the
same comparison. -/
theorem abelianCoverCuspClass_of_markedCover {H K I J : Subgroup G} [H.Normal] [K.Normal]
    (e : G ≃ₜ* G) (a : G) (hH : H.map e.toMonoidHom = K)
    (hI : (I.map e.toMonoidHom).map (MulAut.conj a).toMonoidHom = J)
    (x y : G) (hx : x ∈ H) (hy : y ∈ K) (hxy : a * e x * a⁻¹ = y)
    (hc : ∀ i ∈ I, Commute i x) (hc' : ∀ j ∈ J, Commute j y)
    (t : DoubleCoset.Quotient (H : Set G) (I : Set G)) :
    let eHK : H →ₜ* K :=
      ⟨(e.toMonoidHom.comp H.subtype).codRestrict K (fun z => hH.le ⟨z, z.property, rfl⟩),
        (e.continuous.comp continuous_subtypeVal).subtype_mk _⟩
    TopologicalAbelianization.map eHK (abelianCoverCuspClass H I x hx hc t) =
      abelianCoverCuspClass K J y hy hc'
        (EtaleFundamentalGroups.Inertia.markedCoverDoubleCosetEquiv
          e.toMulEquiv H K I J a hH hI t) := by
  intro eHK
  refine Quotient.inductionOn t ?_
  intro g
  change TopologicalAbelianization.map eHK (TopologicalAbelianization.mk H _) =
    TopologicalAbelianization.mk K _
  rw [TopologicalAbelianization.map_apply_mk]
  apply congrArg (TopologicalAbelianization.mk K)
  apply Subtype.ext
  change e (g * x * g⁻¹) = (e g * a⁻¹) * y * (e g * a⁻¹)⁻¹
  rw [map_mul, map_mul, map_inv, ← hxy]
  group

/-- A compatible sequence of cusp labels in open geometric abelian covers
is represented by a single element of the original geometric group. -/
theorem exists_representative_of_compatible_abelianCoverCuspFibers [CompactSpace G]
    (U : ℕ → OpenSubgroup (TopologicalAbelianization G)) (hU : Antitone U)
    (I : Subgroup G)
    (t : ∀ n, DoubleCoset.Quotient
      ((((U n : Subgroup (TopologicalAbelianization G)).comap
        (TopologicalAbelianization.mk G))) : Set G) (I : Set G))
    (ht : ∀ n, abelianCoverCuspFiberRestriction
      (Subgroup.comap_mono (hU (Nat.le_succ n))) (t (n + 1)) = t n) :
    ∃ g : G, ∀ n, DoubleCoset.mk ((U n : Subgroup (TopologicalAbelianization G)).comap
      (TopologicalAbelianization.mk G)) I g = t n := by
  let f := TopologicalAbelianization.mkₜ G
  let H := fun n => (U n : Subgroup (TopologicalAbelianization G)).comap f.toMonoidHom
  let J := fun n => (U n : Subgroup (TopologicalAbelianization G)) ⊔ I.map f.toMonoidHom
  let S := fun n => {g : G | DoubleCoset.mk (H n) I g = t n}
  have hnonempty (n : ℕ) : (S n).Nonempty := ⟨(t n).out, DoubleCoset.out_eq' (t n)⟩
  have hclose (n : ℕ) : IsClosed (S n) := by
    let e := abelianCoverCuspFiberEquiv (U n : Subgroup (TopologicalAbelianization G)) I
    have hJopen : IsOpen (J n : Set (TopologicalAbelianization G)) :=
      Subgroup.isOpen_mono le_sup_left (U n).isOpen'
    let : IsClosed (J n : Set (TopologicalAbelianization G)) :=
      (⟨J n, hJopen⟩ : OpenSubgroup (TopologicalAbelianization G)).isClosed
    have hf : Continuous (fun g : G => QuotientGroup.mk' (J n) (f g)) :=
      QuotientGroup.continuous_mk.comp f.continuous
    convert isClosed_eq hf (continuous_const (y := e (t n))) using 1
    ext g
    exact (e.injective.eq_iff (a := DoubleCoset.mk (H n) I g) (b := t n)).symm
  have hdecreasing (n : ℕ) : S (n + 1) ⊆ S n := by
    intro g hg
    change DoubleCoset.mk (H (n + 1)) I g = t (n + 1) at hg
    change DoubleCoset.mk (H n) I g = t n
    exact (congrArg (abelianCoverCuspFiberRestriction
      (Subgroup.comap_mono (hU (Nat.le_succ n)))) hg).trans (ht n)
  obtain ⟨g, hg⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    S hdecreasing hnonempty (hclose 0).isCompact hclose
  exact ⟨g, Set.mem_iInter.mp hg⟩

/-- The point-mass conclusion on the actual prime-power tower gives a
geometric conjugate of the chosen cusp generator. -/
theorem exists_conjugate_of_classes_at_compatible_cusp_lifts
    [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] {p : ℕ} [Fact p.Prime]
    (hA : TopologicallyFinitelyGenerated (TopologicalAbelianization G))
    (hP : HasOpenNormalBasisInClass (FiniteGroupClass.pGroup p) (TopologicalAbelianization G))
    (hmet : ∀ a ∈ Subgroup.closedCommutator G, ∀ b ∈ Subgroup.closedCommutator G,
      a * b = b * a)
    (I : Subgroup G) (x z : G) (hz : TopologicalAbelianization.mk G z =
      TopologicalAbelianization.mk G x) (hcentral : ∀ i ∈ I, Commute i x) :
    let f := TopologicalAbelianization.mk G
    let C : ClosedSubgroup (TopologicalAbelianization G) :=
      ⟨(Subgroup.zpowers (f x)).topologicalClosure, Subgroup.isClosed_topologicalClosure _⟩
    let U := cuspPowerCoverAbelian (p := p) hA C
    let H := fun n => ((U n : Subgroup (TopologicalAbelianization G)).comap f)
    let : ∀ n, (H n).Normal := fun n => inferInstanceAs
      (((U n : Subgroup (TopologicalAbelianization G)).comap f).Normal)
    ∀ (t : ∀ n, DoubleCoset.Quotient (H n : Set G) (I : Set G))
      (_ht : ∀ n, abelianCoverCuspFiberRestriction
        (Subgroup.comap_mono (cuspPowerCoverAbelian_antitone hA C (Nat.le_succ n)))
          (t (n + 1)) = t n)
      (hx : ∀ n, x ∈ H n) (hzH : ∀ n, z ∈ H n),
      (∀ n, abelianCoverCuspClass (H n) I x (hx n) hcentral (t n) =
        TopologicalAbelianization.mk (H n) ⟨z, hzH n⟩) →
      ∃ g : G, z = g * x * g⁻¹ := by
  intro f C U H hH t ht hx hzH hclasses
  obtain ⟨g, hg⟩ := exists_representative_of_compatible_abelianCoverCuspFibers U
    (cuspPowerCoverAbelian_antitone hA C) I t ht
  let y := g * x * g⁻¹
  have hyA : f y = f x := by
    change f (g * x * g⁻¹) = f x
    rw [map_mul, map_mul, map_inv, mul_comm (f g), mul_inv_cancel_right]
  have hyv : ∀ n, y ∈ H n := fun n => (hH n).conj_mem x (hx n) g
  have htors (n : ℕ) : z * y⁻¹ ∈ ⁅H n, H n⁆.topologicalClosure := by
    let zn : H n := ⟨z, hzH n⟩
    let yn : H n := ⟨y, hyv n⟩
    have hab : TopologicalAbelianization.mk (H n) yn =
        TopologicalAbelianization.mk (H n) zn := by
      have hc := hclasses n
      rw [← hg n] at hc
      exact hc
    have hmem : zn * yn⁻¹ ∈ Subgroup.closedCommutator (H n) := by
      apply TopologicalAbelianization.mk_eq_one_iff.mp
      rw [map_mul, map_inv, hab, mul_inv_cancel]
    have hclosed : IsClosed (H n : Set G) := (cuspPowerCover (p := p) hA C n).isClosed
    rw [← map_closedCommutator_subtype (H n) hclosed]
    exact ⟨zn * yn⁻¹, hmem, rfl⟩
  have hzy : TopologicalAbelianization.mk G z = TopologicalAbelianization.mk G y :=
    hz.trans hyA.symm
  have hEq : (⟨(Subgroup.zpowers (f y)).topologicalClosure,
      Subgroup.isClosed_topologicalClosure _⟩ : ClosedSubgroup (TopologicalAbelianization G)) = C :=
    congrArg (fun a => (⟨(Subgroup.zpowers a).topologicalClosure,
      Subgroup.isClosed_topologicalClosure _⟩ : ClosedSubgroup (TopologicalAbelianization G))) hyA
  obtain ⟨a, _, ha⟩ := exists_commutator_conjugacy_of_eq_on_cuspPowerCovers
    (p := p) hA hP hmet y z hzy (by
      rw [hEq]
      exact htors)
  refine ⟨a * g, ha.trans ?_⟩
  change a * (g * x * g⁻¹) * a⁻¹ = (a * g) * x * (a * g)⁻¹
  group

end AnabelianGeometry.CuspidalInertia

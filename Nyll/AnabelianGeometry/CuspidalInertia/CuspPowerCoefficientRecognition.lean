module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AnabelianGeometry.CuspidalInertia.CuspCoverFiberSystem
public import Nyll.AnabelianGeometry.CuspidalInertia.InvariantCuspCoefficients
public import Nyll.ProCGroups.Abelian.AbelianProPModule
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-! # Invariant cusp coefficients give conjugacy on the actual power tower -/

@[expose] public section

open ProCGroups ProCGroups.Abelian ProCGroups.FiniteGeneration ProCGroups.ProC
open ProCGroups.InverseSystems

namespace AnabelianGeometry.CuspidalInertia

local instance cuspCoefficientAbelianizationTDS (H : Type*) [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] [CompactSpace H] [TotallyDisconnectedSpace H] :
    TotallyDisconnectedSpace (TopologicalAbelianization H) :=
  ProCGroups.totallyDisconnectedSpace_quotient_closedNormal
    (Subgroup.closedCommutator H) (Subgroup.isClosed_closedCommutator H)

/-- An open subgroup of the geometric pro-p group has a pro-p abelianization. -/
theorem cuspCoverAbelianization_hasOpenNormalBasis
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
    {p : ℕ} [Fact p.Prime] (hG : HasOpenNormalBasisInClass (FiniteGroupClass.pGroup p) G)
    (H : OpenSubgroup G) :
    HasOpenNormalBasisInClass (FiniteGroupClass.pGroup p)
      (TopologicalAbelianization (H : Subgroup G)) := by
  let : CompactSpace (H : Subgroup G) := isCompact_iff_compactSpace.mp H.isClosed.isCompact
  let C := FiniteGroupClass.pGroup_formation p
  have hH := HasOpenNormalBasisInClass.of_isClosed_subgroup C.isomClosed
    (FiniteGroupClass.pGroup_subgroupClosed p) hG (H : Subgroup G) H.isClosed
  exact HasOpenNormalBasisInClass.of_surjective C hH
    (TopologicalAbelianization.mkₜ (H : Subgroup G))
    (TopologicalAbelianization.surjective_mk (H : Subgroup G))

/-- Once the actual cover classes have invariant augmentation-one
coefficients and the action has at most one finite orbit on the compatible
lifts, the given element is conjugate to the chosen inertia element. -/
theorem exists_cusp_conjugate_of_invariant_powerCover_coefficients
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
    {p : ℕ} [Fact p.Prime] (hG : HasOpenNormalBasisInClass (FiniteGroupClass.pGroup p) G)
    (hA : TopologicallyFinitelyGenerated (TopologicalAbelianization G))
    (hmet : ∀ a ∈ Subgroup.closedCommutator G, ∀ b ∈ Subgroup.closedCommutator G,
      a * b = b * a)
    (I : Subgroup G) (x z : G) (hz : TopologicalAbelianization.mk G z =
      TopologicalAbelianization.mk G x) (hcentral : ∀ i ∈ I, Commute i x) :
    let f := TopologicalAbelianization.mk G
    let C : ClosedSubgroup (TopologicalAbelianization G) :=
      ⟨(Subgroup.zpowers (f x)).topologicalClosure, Subgroup.isClosed_topologicalClosure _⟩
    let U := cuspPowerCoverAbelian (p := p) hA C
    let hU := cuspPowerCoverAbelian_antitone (p := p) hA C
    let H := cuspPowerCover (p := p) hA C
    let : ∀ n, (H n : Subgroup G).Normal := fun n => inferInstanceAs
      (((U n : Subgroup (TopologicalAbelianization G)).comap f).Normal)
    let S := abelianCoverCuspFiberSystem U hU I
    let : ∀ n, Fintype (S.X n) := fun n => Fintype.ofFinite (S.X n)
    let : ∀ n, CompactSpace (H n : Subgroup G) := fun n =>
      isCompact_iff_compactSpace.mp (H n).isClosed.isCompact
    let : ∀ n, Module ℤ_[p] (Additive (TopologicalAbelianization (H n : Subgroup G))) := fun n =>
        abelianProPModule p (cuspCoverAbelianization_hasOpenNormalBasis hG (H n))
    ∀ (P : Type*) [Group P] [∀ n, MulAction P (S.X n)]
      (_horbit : ∀ n (t : S.X n), ∃ r : ℕ, Nat.card (MulAction.orbit P t) = p ^ r)
      (hequiv : ∀ i j (hij : i ≤ j) (g : P) (t : S.X j), S.map hij (g • t) = g • S.map hij t)
      (hx : ∀ n, x ∈ H n) (hzH : ∀ n, z ∈ H n)
      (w : ∀ n, S.X n →₀ ℤ_[p]) (_hw : IsInvariantCuspCoefficientFamily (P := P) S w),
      let : MulAction P S.inverseLimit := cuspInverseLimitAction S hequiv
      (∀ a b : S.inverseLimit, (MulAction.orbit P a).Finite →
        (MulAction.orbit P b).Finite → a = b) →
      (∀ n, Finsupp.linearCombination ℤ_[p]
        (fun t : S.X n => Additive.ofMul
          (abelianCoverCuspClass (H n : Subgroup G) I x (hx n) hcentral t)) (w n) =
        Additive.ofMul (TopologicalAbelianization.mk (H n : Subgroup G) ⟨z, hzH n⟩)) →
      ∃ g : G, z = g * x * g⁻¹ := by
  intro f C U hU H hnormal S hfinite hcompact hmod P hP haction horbit hequiv hx hzH w hw hS
    hunique hsum
  obtain ⟨t, _, hpoint⟩ := eq_single_of_unique_finite_cuspOrbit_of_primePower_orbits
    S horbit hequiv w hw hunique
  have hApro := HasOpenNormalBasisInClass.of_surjective (FiniteGroupClass.pGroup_formation p)
    hG (TopologicalAbelianization.mkₜ G) (TopologicalAbelianization.surjective_mk G)
  refine exists_conjugate_of_classes_at_compatible_cusp_lifts hA hApro hmet I x z hz hcentral
    t.val (fun n => t.property n (n + 1) (Nat.le_succ n)) hx hzH ?_
  intro n
  apply Additive.ofMul.injective
  have h := hsum n
  rw [hpoint n, Finsupp.linearCombination_single, one_smul] at h
  exact h

end AnabelianGeometry.CuspidalInertia

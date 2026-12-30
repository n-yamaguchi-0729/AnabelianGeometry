module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AnabelianGeometry.CuspidalInertia.AbelianCoverCuspFiber
public import Nyll.ProCGroups.Abelian.AbelianProPModule
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-! # Normal closure supplies the cusp coefficients on each finite cover -/

@[expose] public section

open ProCGroups ProCGroups.Abelian ProCGroups.Completion ProCGroups.ProC

namespace AnabelianGeometry.CuspidalInertia

/-- The class of an element of the closed normal closure of `x` is in
the finite span of the classes of `x` at the double-coset cusp labels. -/
theorem abelianCover_mem_cuspClass_span_of_mem_closedNormalClosure
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {p : ℕ} [Fact p.Prime]
    (H I : Subgroup G) [hHn : H.Normal] (hH : IsClosed (H : Set G))
    (hP : HasOpenNormalBasisInClass (FiniteGroupClass.pGroup p) (TopologicalAbelianization H))
    [CompactSpace (TopologicalAbelianization H)]
    [TotallyDisconnectedSpace (TopologicalAbelianization H)]
    [Finite (DoubleCoset.Quotient (H : Set G) (I : Set G))]
    (x : G) (hx : x ∈ H) (hc : ∀ i ∈ I, Commute i x)
    (z : H) (hz : (z : G) ∈ (Subgroup.normalClosure ({x} : Set G)).topologicalClosure) :
    let A := TopologicalAbelianization H
    let : Module ℤ_[p] (Additive A) := abelianProPModule p hP
    let b := fun t => Additive.ofMul (abelianCoverCuspClass H I x hx hc t)
    Additive.ofMul (TopologicalAbelianization.mk H z) ∈ Submodule.span ℤ_[p] (Set.range b) := by
  classical
  intro A moduleA b
  let T := DoubleCoset.Quotient (H : Set G) (I : Set G)
  let : Fintype T := Fintype.ofFinite T
  let f : T → A := abelianCoverCuspClass H I x hx hc
  let B : Submodule ℤ_[p] (Additive A) := Submodule.span ℤ_[p] (Set.range b)
  let D : Subgroup A := B.toAddSubgroup.toSubgroup
  let m := TopologicalAbelianization.mkₜ H
  let L := (D.comap m.toMonoidHom).map H.subtype
  let F : (T → ℤ_[p]) → A := fun a =>
    ∏ t, padicPowerHom p hP (f t) (Multiplicative.ofAdd (a t))
  have hF : Continuous F := continuous_finsetProd _ (fun t _ =>
    ((padicPowerHom p hP (f t)).continuous.comp continuous_ofAdd).comp (continuous_apply t))
  have hFsum (a : T → ℤ_[p]) : Additive.ofMul (F a) =
      Finsupp.linearCombination ℤ_[p] b (Finsupp.equivFunOnFinite.symm a) := by
    change Additive.ofMul (∏ t, padicPowerHom p hP (f t) (Multiplicative.ofAdd (a t))) = _
    rw [ofMul_prod, Finsupp.linearCombination_apply,
      Finsupp.sum_fintype (Finsupp.equivFunOnFinite.symm a)
        (fun (t : T) (c : ℤ_[p]) => c • b t) (fun t => zero_smul ℤ_[p] (b t))]
    rfl
  have hD : (D : Set A) = Set.range F := by
    ext a
    change Additive.ofMul a ∈ B ↔ a ∈ Set.range F
    change Additive.ofMul a ∈ Submodule.span ℤ_[p] (Set.range b) ↔ _
    rw [← Finsupp.range_linearCombination]
    constructor
    · rintro ⟨w, hw⟩
      refine ⟨Finsupp.equivFunOnFinite w, Additive.ofMul.injective ?_⟩
      rw [hFsum, Equiv.symm_apply_apply, hw]
    · rintro ⟨w, rfl⟩
      exact ⟨Finsupp.equivFunOnFinite.symm w, (hFsum w).symm⟩
  have hDclosed : IsClosed (D : Set A) := hD ▸ hF.isClosedMap.isClosed_range
  have hL : IsClosed (L : Set G) := hH.isClosedMap_subtypeVal _
    (hDclosed.preimage m.continuous)
  have hle : Subgroup.normalClosure ({x} : Set G) ≤ L := by
    change Subgroup.closure (Group.conjugatesOfSet ({x} : Set G)) ≤ L
    rw [Subgroup.closure_le]
    intro a ha
    obtain ⟨v, hv, hv'⟩ := Group.mem_conjugatesOfSet_iff.mp ha
    have hvx : v = x := Set.mem_singleton_iff.mp hv
    subst v
    obtain ⟨g, rfl⟩ := isConj_iff.mp hv'
    refine ⟨⟨g * x * g⁻¹, hHn.conj_mem x hx g⟩, ?_, rfl⟩
    change b (DoubleCoset.mk H I g) ∈ B
    exact Submodule.subset_span ⟨DoubleCoset.mk H I g, rfl⟩
  obtain ⟨z', hz', he⟩ := Subgroup.topologicalClosure_minimal _ hle hL hz
  have hzz : z' = z := Subtype.ext he
  exact hzz ▸ hz'

end AnabelianGeometry.CuspidalInertia

module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.EtaleFundamentalGroups.GeometricFiber.PointedCoverInjectivity
public import Nyll.EtaleFundamentalGroups.GeometricFiber.MatchedFiberArithmeticCoverTransport
public import Nyll.AnabelianGeometry.CuspidalInertia.ArithmeticMetabelianCuspAction
public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.MetabelianQuotients.ArithmeticProPRetainedCyclicCover

/-! # Native pointed groups of the original retained cyclic covers -/

public section

noncomputable section

open CategoryTheory CategoryTheory.PreGaloisCategory AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open ProCGroups ProCGroups.ProC ProCGroups.Abelian

namespace EtaleFundamentalGroups

universe u v w

local instance compactPointedCyclicKernel
    {P Γ : Type*} [Group P] [TopologicalSpace P] [CompactSpace P]
    [Group Γ] [TopologicalSpace Γ] [T2Space Γ] (π : P →ₜ* Γ) :
    CompactSpace π.toMonoidHom.ker :=
  (ContinuousMonoidHom.isClosed_ker π).isClosedEmbedding_subtypeVal.compactSpace

/-- The actual pointed cyclic cover group is the original preimage of the
retained character kernel, with the literal injection of fundamental groups. -/
theorem exists_pointedRetainedCyclicCoverGroup_equiv
    {U : Scheme.{u}} [ConnectedSpace U] (W : FiniteEtale U) [IsConnected W]
    {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    (x : Spec (.of Ω) ⟶ W.left) (y : Spec (.of Ω) ⟶ U) (hxy : x ≫ W.hom = y)
    (p : ℕ) [Fact p.Prime]
    {Γ : Type v} [Group Γ] [TopologicalSpace Γ] [T2Space Γ]
    {C : Type w} [CommGroup C] [TopologicalSpace C] [DiscreteTopology C]
    (π : π₁ᵉᵗ(y) →ₜ* Γ) (χ : ArithmeticProPMetabelianQuotient p π →ₜ* C)
    (t : Torsor C ((fiber y).obj W))
    (hact : ∀ (g : π₁ᵉᵗ(y)) (z : (fiber y).obj W), g • z =
      t.toMulAction.toSMul.smul (χ (arithmeticProPMetabelianMk p π g)) z) :
    ∃ E : π₁ᵉᵗ(x) ≃ₜ* (originalProPMetabelianCyclicCover p π χ : Subgroup π₁ᵉᵗ(y)),
      ∀ g, (E g).val = pointedFundamentalGroupHom W.hom x y hxy g := by
  let := t
  let H : Subgroup π₁ᵉᵗ(y) := originalProPMetabelianCyclicCover p π χ
  let i := pointedFundamentalGroupHom W.hom x y hxy
  let w := (fiberObjEquivHom y W).symm (Over.homMk x hxy)
  have hw : MulAction.stabilizer π₁ᵉᵗ(y) w = H := by
    ext g
    change g • w = w ↔ χ (arithmeticProPMetabelianMk p π g) = 1
    rw [hact]
    constructor
    · intro h
      let a := χ (arithmeticProPMetabelianMk p π g)
      change a • w = w at h
      have hv := congrArg (fun z : (fiber y).obj W => (z /ₛ w : C)) h
      exact (smul_sdiv a w).symm.trans (hv.trans (sdiv_self w))
    · intro h
      rw [h]
      exact one_smul C w
  have hi : i.toMonoidHom.range = H :=
    (pointedFundamentalGroupHom_range_eq_stabilizer W x y hxy).trans hw
  let : ConnectedSpace W.left := connectedSpace_left_of_isConnected W
  let f : π₁ᵉᵗ(x) →* H := i.toMonoidHom.codRestrict H (fun g => hi.le ⟨g, rfl⟩)
  have hfc : Continuous f := i.continuous.subtype_mk _
  have hfb : Function.Bijective f := by
    constructor
    · intro g h hg
      exact pointedFundamentalGroupHom_injective W x y hxy (congrArg Subtype.val hg)
    · intro g
      obtain ⟨z, hz⟩ := hi.ge g.property
      exact ⟨z, Subtype.ext hz⟩
  exact ⟨ContinuousMulEquiv.ofBijectiveCompactToT2 f hfc hfb, fun _ => rfl⟩

/-- The same pointed group equivalence has the actual arithmetic marking
of the covering scheme, with its original base morphism. -/
theorem exists_pointedRetainedCyclicCoverGroup_equiv_over_base
    {k κ : Type u} [Field k] [Field κ] [Algebra k κ] [IsSepClosure k κ]
    {U : Scheme.{u}} [ConnectedSpace U] (W : FiniteEtale U) [IsConnected W]
    (f : U ⟶ Spec (.of k))
    {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    (x : Spec (.of Ω) ⟶ W.left) (y : Spec (.of Ω) ⟶ U) (hxy : x ≫ W.hom = y)
    (p : ℕ) [Fact p.Prime] {C : Type v} [CommGroup C] [TopologicalSpace C] [DiscreteTopology C] :
    let π := arithmeticFundamentalGroupHom k κ f y
    ∀ (χ : ArithmeticProPMetabelianQuotient p π →ₜ* C) (t : Torsor C ((fiber y).obj W)),
      (∀ (g : π₁ᵉᵗ(y)) (z : (fiber y).obj W), g • z =
        t.toMulAction.toSMul.smul (χ (arithmeticProPMetabelianMk p π g)) z) →
      ∃ E : π₁ᵉᵗ(x) ≃ₜ* (originalProPMetabelianCyclicCover p π χ : Subgroup π₁ᵉᵗ(y)),
        (∀ g, (E g).val = pointedFundamentalGroupHom W.hom x y hxy g) ∧
        ∀ g, π (E g).val = arithmeticFundamentalGroupHom k κ (W.hom ≫ f) x g := by
  intro π χ t hact
  obtain ⟨E, hE⟩ := exists_pointedRetainedCyclicCoverGroup_equiv W x y hxy p π χ t hact
  exact ⟨E, hE, fun g => (congrArg π (hE g)).trans
    (arithmeticFundamentalGroupHom_pointed_comp k κ W.hom f x y hxy g)⟩

/-- An actual intersection computed in the ambient fundamental group is the
exact inverse image in the identified native cover group. -/
theorem pointedCover_groupEquiv_map_of_intersection
    {G A : Type*} [Group G] [Group A] [TopologicalSpace G] [TopologicalSpace A]
    (H D : Subgroup A) (i : G →* A) (E : G ≃ₜ* H)
    (hE : ∀ x, (E x).val = i x) (L : Subgroup G)
    (hL : L.map i = D ⊓ i.range) :
    L.map E.toMonoidHom = D.comap H.subtype := by
  have hi : H.subtype.comp E.toMonoidHom = i := MonoidHom.ext hE
  have hsurj : i.range = H := by
    rw [← hi, MonoidHom.range_comp, MonoidHom.range_eq_top.mpr E.surjective, Subgroup.map_top,
      H.range_subtype]
  apply Subgroup.map_injective H.subtype_injective
  rw [Subgroup.map_map, hi, hL, hsurj, Subgroup.map_comap_eq, H.range_subtype, inf_comm]

end EtaleFundamentalGroups

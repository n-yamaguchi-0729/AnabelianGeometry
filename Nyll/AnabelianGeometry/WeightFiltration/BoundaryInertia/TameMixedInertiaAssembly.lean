module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.EtaleFundamentalGroups.Inertia.BoundaryPlaceStabilizers
public import Nyll.AnabelianGeometry.WeightFiltration.BoundaryInertiaPrimaryImages
public import Nyll.AnabelianGeometry.FiniteField.BoundaryDeckTrace
public import Nyll.ProCGroups.ProC.MaximalQuotients.CofinalCyclicStabilizers

/-! # Recovering closed inertia families from the boundaries of finite covers -/

public section

noncomputable section

open AlgebraicCurve

namespace ProCGroups.ProC

universe u

/-- The literal place boundary of a finite Galois cover, with its deck group
identified with a specified quotient. -/
structure FiniteBoundaryPlaceChart (D : Type u) [Group D] where
  /-- The common constant field. -/
  k : Type
  /-- The base curve's function field. -/
  F : Type
  /-- The top curve's function field. -/
  L : Type
  /-- Field structure on the constants. -/
  [baseField : Field k]
  /-- Field structure on the base function field. -/
  [lowerField : Field F]
  /-- Field structure on the top function field. -/
  [upperField : Field L]
  /-- Inclusion of constants into the base function field. -/
  [baseLower : Algebra k F]
  /-- Inclusion of constants into the top function field. -/
  [baseUpper : Algebra k L]
  /-- Function-field extension of the cover. -/
  [fieldExtension : Algebra F L]
  /-- The cover respects the original constant field. -/
  [scalarTower : IsScalarTower k F L]
  /-- The function-field extension is finite. -/
  [finiteExtension : FiniteDimensional F L]
  /-- The function-field extension is Galois. -/
  [galoisExtension : IsGalois F L]
  /-- The omitted places of the base curve. -/
  boundary : Set (Place k F)
  /-- The identification of the specified deck group with the field Galois group. -/
  deck : D ≃* Gal(L/F)
  /-- The omitted points on the top curve form a finite set. -/
  finiteBoundary : Finite (Place.galoisPlacePreimage (L := L) boundary)
  /-- Every stabilizer of a top boundary place is cyclic. -/
  cyclicStabilizer : ∀ x : Place.galoisPlacePreimage (L := L) boundary,
    IsCyclic (MulAction.stabilizer Gal(L/F) x)

attribute [local instance] FiniteBoundaryPlaceChart.baseField FiniteBoundaryPlaceChart.lowerField
  FiniteBoundaryPlaceChart.upperField FiniteBoundaryPlaceChart.baseLower
  FiniteBoundaryPlaceChart.baseUpper FiniteBoundaryPlaceChart.fieldExtension
  FiniteBoundaryPlaceChart.scalarTower FiniteBoundaryPlaceChart.finiteExtension
  FiniteBoundaryPlaceChart.galoisExtension

namespace FiniteBoundaryPlaceChart

variable {D : Type u} [Group D] (C : FiniteBoundaryPlaceChart D)

/-- Places of the original top cover over its boundary. -/
abbrev UpperBoundary : Type :=
  Place.galoisPlacePreimage (L := C.L) C.boundary

/-- Places over the original boundary in the fixed field of a deck subgroup. -/
abbrev IntermediateBoundary (H : Subgroup D) : Type :=
  {v : Place C.k (IntermediateField.fixedField (H.map C.deck.toMonoidHom)) |
    v.restrict C.F ∈ C.boundary}

/-- The actual place action, with the specified identification of the deck group. -/
abbrev action : MulAction D C.UpperBoundary :=
  MulAction.compHom C.UpperBoundary C.deck.toMonoidHom

theorem cyclic_stabilizer :
    let _ : MulAction D C.UpperBoundary := C.action
    ∀ x : C.UpperBoundary, IsCyclic (MulAction.stabilizer D x) := by
  intro action x
  let : MulAction D C.UpperBoundary := action
  let e := (C.deck.subgroupMap (MulAction.stabilizer D x)).trans
    (MulEquiv.subgroupCongr (MulAction.map_stabilizer_compMulEquiv C.deck x))
  exact e.isCyclic.mpr (C.cyclicStabilizer x)

theorem card_subgroup_orbits (H : Subgroup D) :
    let _ : MulAction D C.UpperBoundary := C.action
    Nat.card (MulAction.orbitRel.Quotient H C.UpperBoundary) =
      Nat.card (C.IntermediateBoundary H) :=
  Nat.card_congr (Place.galoisPlacePreimageFixedFieldOrbitEquiv C.boundary C.deck H)

/-- Compare the same finite inertia images before and after identifying the
specified quotient with the actual field Galois group. -/
theorem range_stabilizer_eq_of_field_images
    {S : Type} (I : S → Subgroup D)
    (hI : Set.range (fun i => (I i).map C.deck.toMonoidHom) =
      Set.range (MulAction.stabilizer Gal(C.L/C.F) : C.UpperBoundary → _)) :
    let _ : MulAction D C.UpperBoundary := C.action
    Set.range I = Set.range (MulAction.stabilizer D : C.UpperBoundary → Subgroup D) := by
  let : MulAction D C.UpperBoundary := C.action
  ext H
  constructor
  · rintro ⟨i, rfl⟩
    have h : (I i).map C.deck.toMonoidHom ∈
        Set.range (MulAction.stabilizer Gal(C.L/C.F) : C.UpperBoundary → _) := by
      rw [← hI]
      exact ⟨i, rfl⟩
    obtain ⟨x, hx⟩ := h
    refine ⟨x, Subgroup.map_injective (f := C.deck.toMonoidHom) C.deck.injective ?_⟩
    exact (MulAction.map_stabilizer_compMulEquiv C.deck x).trans hx
  · rintro ⟨x, rfl⟩
    have h : MulAction.stabilizer Gal(C.L/C.F) x ∈
        Set.range (fun i => (I i).map C.deck.toMonoidHom) := by
      rw [hI]
      exact ⟨x, rfl⟩
    obtain ⟨i, hi⟩ := h
    refine ⟨i, Subgroup.map_injective (f := C.deck.toMonoidHom) C.deck.injective ?_⟩
    exact hi.trans (MulAction.map_stabilizer_compMulEquiv C.deck x).symm

end FiniteBoundaryPlaceChart

/-- Matching the boundary counts of the actual intermediate covers at a
cofinal system of levels gives the unique equivariant matching of the
original closed inertia families. -/
theorem existsUnique_equivariantBoundaryEquiv_of_cofinal_placeCharts
    {A : Type u} [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
    [CompactSpace A] [TotallyDisconnectedSpace A]
    {Γ : Type*} [Group Γ] {S T : Type} [Finite S] [Finite T]
    [MulAction Γ S] [MulAction Γ T] (ρ : Γ →* MulAut A)
    (I : S → ClosedSubgroup A) (J : T → ClosedSubgroup A)
    (hI : Function.Injective (fun i => (I i : Subgroup A)))
    (hJ : Function.Injective (fun j => (J j : Subgroup A)))
    (hρI : ∀ g i, (I i : Subgroup A).map (ρ g).toMonoidHom = (I (g • i) : Subgroup A))
    (hρJ : ∀ g j, (J j : Subgroup A).map (ρ g).toMonoidHom = (J (g • j) : Subgroup A))
    (hcharts : ∀ U : OpenNormalSubgroup A, ∃ V : OpenNormalSubgroup A, V ≤ U ∧
      let D := A ⧸ (V : Subgroup A)
      let q := QuotientGroup.mk' (V : Subgroup A)
      ∃ X Y : FiniteBoundaryPlaceChart D,
        Set.range (fun i => ((I i : Subgroup A).map q).map X.deck.toMonoidHom) =
          Set.range (MulAction.stabilizer Gal(X.L/X.F) : X.UpperBoundary → _) ∧
        Set.range (fun j => ((J j : Subgroup A).map q).map Y.deck.toMonoidHom) =
          Set.range (MulAction.stabilizer Gal(Y.L/Y.F) : Y.UpperBoundary → _) ∧
        ∀ H : Subgroup D,
          Nat.card (X.IntermediateBoundary H) = Nat.card (Y.IntermediateBoundary H)) :
    ∃! τ : S ≃ T, (∀ i, (I i : Subgroup A) = (J (τ i) : Subgroup A)) ∧
      (∀ (g : Γ) i, τ (g • i) = g • τ i) := by
  have hR : Set.range I = Set.range J := by
    apply range_closedSubgroup_eq_of_cofinal_cyclic_stabilizer_counts I J
    intro U
    obtain ⟨V, hVU, X, Y, hX, hY, hcounts⟩ := hcharts U
    refine ⟨V, hVU, X.UpperBoundary, Y.UpperBoundary, X.finiteBoundary, Y.finiteBoundary,
      X.action, Y.action, X.range_stabilizer_eq_of_field_images _ hX,
      Y.range_stabilizer_eq_of_field_images _ hY, X.cyclic_stabilizer, Y.cyclic_stabilizer, ?_⟩
    intro H
    exact (X.card_subgroup_orbits H).trans ((hcounts H).trans (Y.card_subgroup_orbits H).symm)
  have hS : Set.range (fun i => (I i : Subgroup A)) = Set.range (fun j => (J j : Subgroup A)) := by
    ext H
    constructor
    · rintro ⟨i, rfl⟩
      have hi : I i ∈ Set.range J := by rw [← hR]; exact ⟨i, rfl⟩
      obtain ⟨j, hj⟩ := hi
      exact ⟨j, congrArg (fun B : ClosedSubgroup A => (B : Subgroup A)) hj⟩
    · rintro ⟨j, rfl⟩
      have hj : J j ∈ Set.range I := by rw [hR]; exact ⟨j, rfl⟩
      obtain ⟨i, hi⟩ := hj
      exact ⟨i, congrArg (fun B : ClosedSubgroup A => (B : Subgroup A)) hi⟩
  exact MulAction.existsUnique_equivariantEquiv_of_inertia_range_eq ρ _ _ hI hJ hρI hρJ hS

end ProCGroups.ProC

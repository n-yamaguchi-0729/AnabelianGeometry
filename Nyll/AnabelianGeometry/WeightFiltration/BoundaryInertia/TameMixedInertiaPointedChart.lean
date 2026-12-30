module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AnabelianGeometry.WeightFiltration.BoundaryInertia.TameMixedInertiaFixedCounts
public import Nyll.AnabelianGeometry.WeightFiltration.BoundaryInertia.TameMixedInertiaCoverChart

/-! # The actual finite boundary chart and its original pointed inertia images -/

@[expose] public section

noncomputable section

open AlgebraicCurve AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open CategoryTheory CategoryTheory.PreGaloisCategory ProCGroups.ProC
open AnabelianGeometry.WeightFiltration SchemeTheory

namespace EtaleFundamentalGroups.Inertia

universe u v

attribute [local instance] FiniteBoundaryPlaceChart.baseField FiniteBoundaryPlaceChart.lowerField
  FiniteBoundaryPlaceChart.upperField FiniteBoundaryPlaceChart.baseLower
  FiniteBoundaryPlaceChart.baseUpper FiniteBoundaryPlaceChart.fieldExtension
  FiniteBoundaryPlaceChart.scalarTower FiniteBoundaryPlaceChart.finiteExtension
  FiniteBoundaryPlaceChart.galoisExtension

section Chart

variable {k : Type} [Field k] {X : Scheme} [IsIntegral X] [IsNormalIntegral X]
  [IsLocallyNoetherian X] [Algebra k X.functionField]
  (W : FiniteEtale X) (hW : IsGalois W) (S : Set (Place k X.functionField))
  {D : Type u} [Group D]

/-- Use the original upper and lower function fields as the finite boundary
chart, with the specified identification of its deck group. -/
def pointedGaloisCoverBoundaryPlaceChart :
    let : IsGalois W := hW
    let : IsIntegral W.left := isIntegral_left_of_isConnected_finiteEtale W
    let F := X.functionField
    let L := W.left.functionField
    let : Algebra F L := finiteEtaleFunctionFieldAlgebra W
    let : FiniteDimensional F L := finiteDimensional_functionField_of_finiteEtale_isConnected W
    let : _root_.IsGalois F L := isGalois_functionField_of_isGalois_finiteEtale W hW
    let : Algebra k L := ((algebraMap F L).comp (algebraMap k F)).toAlgebra
    let : IsScalarTower k F L := IsScalarTower.of_algebraMap_eq' rfl
    ∀ (_e : D ≃* Gal(L/F)) (_hfinite : Finite (Place.galoisPlacePreimage (L := L) S))
      (_hcyclic : ∀ w : Place.galoisPlacePreimage (L := L) S,
        IsCyclic (MulAction.stabilizer Gal(L/F) w)),
      FiniteBoundaryPlaceChart D := by
  intro galois integral F L alg fin fgalois algk tower e hfinite hcyclic
  exact
    { k := k
      F := F
      L := L
      baseField := inferInstance
      lowerField := inferInstance
      upperField := inferInstance
      baseLower := inferInstance
      baseUpper := algk
      fieldExtension := alg
      scalarTower := tower
      finiteExtension := fin
      galoisExtension := fgalois
      boundary := S
      deck := e
      finiteBoundary := hfinite
      cyclicStabilizer := hcyclic }

variable [IsAlgClosed k] [IsCurveOver k X.functionField] [ConnectedSpace X]
  (Ω : Type) [Field Ω] [Algebra X.functionField Ω] [IsSepClosure X.functionField Ω]
  [IsSepClosed Ω] [∀ s : S, Algebra s.val.toValuationSubring Ω]
  [∀ s : S, IsScalarTower s.val.toValuationSubring X.functionField Ω]
  (Q : ∀ s : S, Ideal (integralClosure s.val.toValuationSubring Ω))
  [∀ s, (Q s).IsMaximal]

/-- The original inertia images in the specified finite quotient are exactly
the actual place stabilizers. The quotient comparison is verified on every
original pointed element, so this uses the same geometric inertia family. -/
theorem range_pointedBoundaryPlaceChart_inertia
    (w : (fiber (X.genericExtensionMorphism Ω)).obj W) :
    let : IsGalois W := hW
    let : IsIntegral W.left := isIntegral_left_of_isConnected_finiteEtale W
    let F := X.functionField
    let L := W.left.functionField
    let : Algebra F L := finiteEtaleFunctionFieldAlgebra W
    let : FiniteDimensional F L := finiteDimensional_functionField_of_finiteEtale_isConnected W
    let : _root_.IsGalois F L := isGalois_functionField_of_isGalois_finiteEtale W hW
    let : Algebra k L := ((algebraMap F L).comp (algebraMap k F)).toAlgebra
    let : IsScalarTower k F L := IsScalarTower.of_algebraMap_eq' rfl
    let xi := X.genericExtensionMorphism Ω
    let d := finiteEtaleGaloisCoverFunctionFieldQuotientMonoidHom xi W hW w
    ∀ (e : D ≃* Gal(L/F)) (_hAb : IsMulCommutative Gal(L/F))
      {A : Type v} [Group A] (a : π₁ᵉᵗ(xi) →* A) (q : A →* D),
      (∀ g, e (q (a g)) = d g) →
      Set.range (fun s : S =>
        (((genericPlaceInertia X s.val (Q s)).map a).map q).map e.toMonoidHom) =
        Set.range (MulAction.stabilizer Gal(L/F) : Place.galoisPlacePreimage (L := L) S → _) := by
  intro galois integral F L alg fin fgalois algk tower xi d e hAb A gr a q h
  have hr (s : S) :
      (((genericPlaceInertia X s.val (Q s)).map a).map q).map e.toMonoidHom =
        (genericPlaceInertia X s.val (Q s)).map d := by
    apply Subgroup.ext
    intro γ
    constructor
    · rintro ⟨_, ⟨_, ⟨x, hx, rfl⟩, rfl⟩, rfl⟩
      exact ⟨x, hx, (h x).symm⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨q (a x), ⟨a x, ⟨x, hx, rfl⟩, rfl⟩, h x⟩
  exact (congrArg Set.range (funext hr)).trans
    (range_pointedCoverBoundaryInertia_eq_stabilizers Ω S Q W hW w hAb)

end Chart

end EtaleFundamentalGroups.Inertia

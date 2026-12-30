/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.GeometricBoundaryPlaceCardinality
public import Nyll.AnabelianGeometry.GeometricFundamentalGroup.OpenCurves.OpenCurveTorsionFree
public import Nyll.AnabelianGeometry.GeometricFundamentalGroup.CurveH1Cardinality
public import Nyll.AlgebraicCurves.Geometry.IsClosedSingletonNeGenericPoint

/-! # Geometric boundary and abelianization on the literal affine curve -/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicCurve
open AlgebraicGeometry.FiniteEtale AlgebraicGeometry.SmoothProperCurve
open EtaleFundamentalGroups ProCGroups.Abelian
open AnabelianGeometry.FiniteField AnabelianGeometry.GeometricFundamentalGroup

namespace AnabelianGeometry.ArithmeticIsomorphisms

section Curve

variable (k K : Type) [Field k] [Field K] [Algebra k K] [IsAlgClosed K]
  {X C : Scheme} [IsIntegral X] [IsAffine X]
  (c : C ⟶ Spec (.of k)) [IsProper c] [SmoothOfRelativeDimension 1 c]
  [GeometricallyIntegral c] (j : X ⟶ C) [IsOpenImmersion j]

local notation "b" => Spec.algebraMap k K
local notation "U" => (pullback b (j ≫ c) : Scheme)
local notation "D" => (pullback b c : Scheme)
local notation "jK" => coefficientModelMap b c j
local notation "cK" => pullback.fst b c

omit [IsAffine X] in
/-- The number of geometric rational punctures is the cardinality of the
literal complement in the scalar-extended proper curve. -/
theorem geometricBoundaryPoint_card_eq_literalComplement [IsIntegral U] :
    Nat.card (GeometricBoundaryPoint k K c j) = Nat.card ((Set.range jK)ᶜ : Set D) := by
  let : IsIntegral D := GeometricallyIntegral.geometrically_isIntegral (f := c)
    b (pullback.snd b c) cK (IsPullback.of_hasPullback b c).flip
  let : Algebra K (D : Scheme).functionField := (baseToFunctionField cK).toAlgebra
  let M := CurveModel.ofSmoothProperCurve cK
  let : IsOpenImmersion jK := MorphismProperty.of_isPullback (P := @IsOpenImmersion)
    (coefficientBaseChange_isPullback b c j).flip inferInstance
  let T := ((Set.range jK)ᶜ : Set D)
  have hGen : genericPoint D ∈ Set.range jK :=
    ((genericPoint_spec D).mem_open_set_iff (show U ⟶ D from jK).isOpenEmbedding.isOpen_range).mpr
      ⟨jK (genericPoint U), Set.mem_univ _, Set.mem_range_self _⟩
  let r : T ≃ {z : closedPoints D // z.val ∉ Set.range jK} :=
    { toFun := fun z => ⟨⟨z.val, isClosed_singleton_of_ne_genericPoint cK z.val
          (fun h => z.property (h.symm ▸ hGen))⟩, z.property⟩
      invFun := fun z => ⟨z.val.val, z.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let e := M.placeEquiv.symm.subtypeEquivOfSubtype
    (p := fun z : closedPoints M.C => z.val ∉ Set.range jK)
  exact Nat.card_congr ((geometricBoundaryPointEquiv_baseChangeBoundaryPlaces k K c j).trans
    (e.trans r.symm))

omit [IsIntegral X] in
/-- The full geometric étale abelianization of the literal affine open
in characteristic zero is torsion-free at every geometric point. -/
theorem isMulTorsionFree_geometricAbelianization_of_affine [CharZero K] [IsIntegral U]
    {Ω : Type} [Field Ω] [IsSepClosed Ω] (x : Spec (.of Ω) ⟶ U) :
    IsMulTorsionFree (TopologicalAbelianization (Aut (fiber x))) := by
  let : IsIntegral D := GeometricallyIntegral.geometrically_isIntegral (f := c)
    b (pullback.snd b c) cK (IsPullback.of_hasPullback b c).flip
  let : Algebra K (D : Scheme).functionField := (baseToFunctionField cK).toAlgebra
  let M := CurveModel.ofSmoothProperCurve cK
  let hOpen : IsOpenImmersion jK := MorphismProperty.of_isPullback (P := @IsOpenImmersion)
    (coefficientBaseChange_isPullback b c j).flip inferInstance
  let : IsOpenImmersion (show U ⟶ M.C from jK) := hOpen
  let : IsAffine U := inferInstance
  let : Nonempty U := ⟨x (IsLocalRing.closedPoint Ω)⟩
  obtain ⟨p⟩ := (Nat.card_pos_iff.mp (openBoundary_card_pos_of_isAffine M jK)).1
  exact AnabelianGeometry.isMulTorsionFree_abelianization_fundamentalGroup_open_curve
    M jK ⟨p.val, p.property⟩ x

end Curve

end AnabelianGeometry.ArithmeticIsomorphisms

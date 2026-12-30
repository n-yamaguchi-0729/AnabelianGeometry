/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.ConstantCovers.ConstantFieldGeometricCriterion
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.Fields.FiniteConstantsInClosure
public import Nyll.EtaleFundamentalGroups.GaloisCovers.ConstantBaseChangeCompactification
public import Nyll.SchemeTheory.FunctionFields.GeometricIntegrality
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth

/-!
# Geometry of one actual constant stage

All fields below are proved properties of the fixed constant-field pullbacks.
No point correspondence, restriction square or conjugation law is an input.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open EtaleFundamentalGroups FunctionField

namespace AnabelianGeometry.FiniteField.ArithmeticSection.ConstantPointStageGeometry

variable (k κ : Type) [Field k] [Finite k] [Field κ] [Algebra k κ] [IsSepClosed κ]
  (n : ℕ) [NeZero n]

local notation "E" =>
  FiniteGaloisIntermediateField.toIntermediateField (finiteConstantsInClosure k κ n)

local instance constantsFinite : Finite E := finite_finiteConstantsInClosure k κ n

local instance constantsFiniteDimensional : FiniteDimensional k E :=
  (finiteConstantsInClosure k κ n).finiteDimensional

local instance constantsSpecEtale :
    IsFiniteEtale (Spec.map (CommRingCat.ofHom (algebraMap k E))) :=
  constantField_specMap_isFiniteEtale k E

variable {X U : Scheme} (c : X ⟶ Spec (.of k)) (j : U ⟶ X)

local notation "W" =>
  (CategoryTheory.Functor.obj (pullback (j ≫ c))) (originalConstantFieldCover k E)
local notation "cE" => constantBaseChangeCompactificationStructure k E c

/-- Proofs of the geometric properties of this fixed, single constant stage. -/
structure Data : Prop where
  /-- The selected constant field is finite as a set. -/
  finiteConstants : Finite E
  /-- The selected constants form a finite extension of the original field. -/
  finiteDimensionalConstants : FiniteDimensional k E
  /-- The original inclusion of constants gives a finite étale spectrum map. -/
  finiteEtaleConstants : IsFiniteEtale (Spec.map (CommRingCat.ofHom (algebraMap k E)))
  /-- The actual constant pullback of the open curve is integral. -/
  openIntegral : IsIntegral (W).left
  /-- The actual compactification remains smooth of relative dimension one. -/
  compactSmooth : SmoothOfRelativeDimension 1 cE
  /-- The actual compactification remains geometrically integral. -/
  compactGeometricallyIntegral : GeometricallyIntegral cE

variable [IsIntegral U] [IsNormalIntegral U] [IsOpenImmersion j]
  [SmoothOfRelativeDimension 1 c] [GeometricallyIntegral c]

local instance openGeometricallyIntegral : GeometricallyIntegral (j ≫ c) := by
  let openSurjective : Surjective (j ≫ c) :=
    ⟨fun y => ⟨Nonempty.some inferInstance, Subsingleton.elim _ y⟩⟩
  exact GeometricallyIntegral.comp_of_isOpenImmersion j c

/-- Existing finite-field and base-change constructions supply every component. -/
theorem canonical : Data (k := k) (κ := κ) (n := n) (c := c) (j := j) where
  finiteConstants := finite_finiteConstantsInClosure k κ n
  finiteDimensionalConstants := (finiteConstantsInClosure k κ n).finiteDimensional
  finiteEtaleConstants := constantField_specMap_isFiniteEtale k E
  openIntegral := by
    have : GeometricallyIrreducible (j ≫ c) :=
      (GeometricallyIntegral.eq_geometricallyReduced_inf_geometricallyIrreducible.le _ _ _
        (openGeometricallyIntegral (k := k) (c := c) (j := j))).2
    have : GeometricallyConnected (j ≫ c) :=
      GeometricallyIrreducible.geometricallyConnected (j ≫ c)
    have : PreGaloisCategory.IsConnected W := constantCover_isConnected k E (j ≫ c)
    exact isIntegral_left_of_isConnected_finiteEtale W
  compactSmooth := inferInstanceAs (SmoothOfRelativeDimension 1
    (Limits.pullback.fst (originalConstantFieldCover k E).hom c))
  compactGeometricallyIntegral := inferInstanceAs (GeometricallyIntegral
    (Limits.pullback.fst (originalConstantFieldCover k E).hom c))

end AnabelianGeometry.FiniteField.ArithmeticSection.ConstantPointStageGeometry

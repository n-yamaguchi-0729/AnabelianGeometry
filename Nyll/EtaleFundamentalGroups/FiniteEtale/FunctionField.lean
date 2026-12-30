/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

import StacksFrontier.AlgebraicGeometry.Curves.GenusZeroProjectiveLine
import StacksFrontier.AlgebraicGeometry.Curves.InseparableFrobeniusChainAssembly
import StacksFrontier.AlgebraicGeometry.ResolutionOfSurfaces.Boundedness.SeparableGoUpTrace
public import Nyll.EtaleFundamentalGroups.FiniteEtale.Integral
public import StacksFrontier.AlgebraicGeometry.FunctionField.DominantMap

/-!
# Function fields of connected finite-etale covers

A connected finite-etale cover of a normal integral scheme
has a canonical finite separable extension of function fields.
-/

@[expose] public section

noncomputable section

open CategoryTheory TopologicalSpace
open CategoryTheory.PreGaloisCategory
open AlgebraicGeometry

namespace EtaleFundamentalGroups

universe u

/-- The structure morphism of a connected finite-etale cover of an integral
scheme has dense image. -/
theorem finiteEtale_hom_denseRange_of_isConnected
    {X : Scheme.{u}} [IsIntegral X] [IsNormalIntegral X]
    (Y : FiniteEtale X) [IsConnected Y] : DenseRange Y.hom := by
  let : IsIntegral Y.left :=
    isIntegral_left_of_isConnected_finiteEtale Y
  let f : Y.left ⟶ X := Y.hom
  have : IsFiniteEtale f := Y.prop
  exact f.surjective.denseRange

/-- The canonical algebra structure on the function field of a connected
finite-etale cover. -/
@[reducible] noncomputable def finiteEtaleFunctionFieldAlgebra
    {X : Scheme.{u}} [IsIntegral X] [IsNormalIntegral X]
    (Y : FiniteEtale X) [IsConnected Y] :
    let : IsIntegral Y.left :=
      isIntegral_left_of_isConnected_finiteEtale Y
    Algebra X.functionField Y.left.functionField := by
  intro hY
  let f : Y.left ⟶ X := Y.hom
  have : IsDominant f := ⟨finiteEtale_hom_denseRange_of_isConnected Y⟩
  exact (AlgebraicGeometry.functionFieldMap f).toAlgebra

/-- A connected finite-etale cover induces a finite-dimensional extension of
function fields. -/
theorem finiteDimensional_functionField_of_finiteEtale_isConnected
    {X : Scheme.{u}} [IsIntegral X] [IsNormalIntegral X]
    (Y : FiniteEtale X) [IsConnected Y] :
    let : IsIntegral Y.left :=
      isIntegral_left_of_isConnected_finiteEtale Y
    let : Algebra X.functionField Y.left.functionField :=
      finiteEtaleFunctionFieldAlgebra Y
    FiniteDimensional X.functionField Y.left.functionField := by
  intro hY hAlg
  let f : Y.left ⟶ X := Y.hom
  have : IsFiniteEtale f := Y.prop
  have : Surjective f := IsFiniteEtale.surjective f
  change @FiniteDimensional X.functionField Y.left.functionField _ _
    (AlgebraicGeometry.functionFieldMap f).toAlgebra.toModule
  rw [functionFieldMap_eq_dominantFunctionFieldMap]
  exact SeparableGoUp.finiteDimensional_functionField f

/-- A connected finite-etale cover induces a separable extension of function
fields. -/
theorem isSeparable_functionField_of_finiteEtale_isConnected
    {X : Scheme.{u}} [IsIntegral X] [IsNormalIntegral X]
    (Y : FiniteEtale X) [IsConnected Y] :
    let : IsIntegral Y.left :=
      isIntegral_left_of_isConnected_finiteEtale Y
    let : Algebra X.functionField Y.left.functionField :=
      finiteEtaleFunctionFieldAlgebra Y
    Algebra.IsSeparable X.functionField Y.left.functionField := by
  intro hY hAlg
  let f : Y.left ⟶ X := Y.hom
  have : IsFiniteEtale f := Y.prop
  have hf : DenseRange f := finiteEtale_hom_denseRange_of_isConnected Y
  have : IsDominant f := ⟨hf⟩
  change @Algebra.IsSeparable X.functionField Y.left.functionField _ _
    (AlgebraicGeometry.functionFieldMap f).toAlgebra
  exact (isSeparable_functionField_iff_residueField f).mpr inferInstance

end EtaleFundamentalGroups

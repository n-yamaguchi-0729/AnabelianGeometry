/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import StacksFrontier.AlgebraicGeometry.Curves.InseparableFactorizationChain

public import Nyll.EtaleFundamentalGroups.FiniteEtale.FunctionField

/-!
# The literal function-field tower of an original finite etale intermediate

Functoriality of the actual function-field maps supplies the scalar tower for the three
original fields. This construction needs no Galois hypothesis.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry
open CategoryTheory.PreGaloisCategory

namespace EtaleFundamentalGroups

private theorem towerOfDominant {U V X : Scheme} [IsIntegral U] [IsIntegral V]
    [IsIntegral X] (a : U ⟶ X) (b : V ⟶ X) (g : U ⟶ V)
    [IsDominant a] [IsDominant b] [IsDominant g] (eq : a = g ≫ b) :
    let _ := (functionFieldMap a).toAlgebra
    let _ := (functionFieldMap b).toAlgebra
    let _ := (functionFieldMap g).toAlgebra
    IsScalarTower X.functionField V.functionField U.functionField := by
  subst a
  intro _ _ _
  exact IsScalarTower.of_algebraMap_eq' (functionFieldMap_comp g b)

/-- The three canonical original function-field algebras form a scalar tower. -/
theorem finiteEtaleFunctionFieldAlgebra_isScalarTower
    {X : Scheme} [IsIntegral X] [IsNormalIntegral X]
    (A B : FiniteEtale X) [IsConnected A] [IsConnected B]
    (f : A ⟶ B) :
    let _ : IsIntegral A.left := isIntegral_left_of_isConnected_finiteEtale A
    let _ : IsIntegral B.left := isIntegral_left_of_isConnected_finiteEtale B
    let _ : IsNormalIntegral B.left := isNormalIntegral_left_of_isConnected_finiteEtale B
    let _ : ConnectedSpace (FiniteEtale.mk f.left).left :=
      IrreducibleSpace.connectedSpace A.left
    let _ : ConnectedSpace B.left := IrreducibleSpace.connectedSpace B.left
    let _ : IsConnected (FiniteEtale.mk f.left) :=
      FiniteEtale.isConnected_of_connectedSpace_left (FiniteEtale.mk f.left)
    let _ : Algebra X.functionField A.left.functionField := finiteEtaleFunctionFieldAlgebra A
    let _ : Algebra X.functionField B.left.functionField := finiteEtaleFunctionFieldAlgebra B
    let _ : Algebra B.left.functionField A.left.functionField :=
      finiteEtaleFunctionFieldAlgebra (FiniteEtale.mk f.left)
    IsScalarTower X.functionField B.left.functionField A.left.functionField := by
  intro hA hB hBnormal hconn hbase hrel algA algB algRel
  let a : A.left ⟶ X := A.hom
  let b : B.left ⟶ X := B.hom
  let g : A.left ⟶ B.left := f.left
  have : IsDominant a := ⟨finiteEtale_hom_denseRange_of_isConnected A⟩
  have : IsDominant b := ⟨finiteEtale_hom_denseRange_of_isConnected B⟩
  have : IsDominant g :=
    ⟨finiteEtale_hom_denseRange_of_isConnected (FiniteEtale.mk f.left)⟩
  exact towerOfDominant a b g (MorphismProperty.Over.w f).symm

end EtaleFundamentalGroups

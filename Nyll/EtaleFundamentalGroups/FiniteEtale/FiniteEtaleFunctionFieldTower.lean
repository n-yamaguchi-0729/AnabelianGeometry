/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.FiniteEtale.FunctionField
public import Nyll.SchemeTheory.FunctionFields.GenericFieldSourceNaturality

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

/-- The three canonical original function-field algebras form a scalar tower. -/
theorem finiteEtaleFunctionFieldAlgebra_isScalarTower
    {X : Scheme} [IsIntegral X] [IsNormalIntegral X]
    (A B : FiniteEtale X) [IsConnected A] [IsConnected B]
    (f : A ⟶ B) :
    let _ : IsIntegral A.left := isIntegral_left_of_isConnected_finiteEtale A
    let _ : IsIntegral B.left := isIntegral_left_of_isConnected_finiteEtale B
    let _ : IsNormalIntegral B.left := isNormalIntegral_left_of_isConnected_finiteEtale B
    let _ : ConnectedSpace (FiniteEtale.mk f.left).left :=
      inferInstanceAs (ConnectedSpace A.left)
    let _ : IsConnected (FiniteEtale.mk f.left) :=
      FiniteEtale.isConnected_of_connectedSpace_left (FiniteEtale.mk f.left)
    let _ : Algebra X.functionField A.left.functionField := finiteEtaleFunctionFieldAlgebra A
    let _ : Algebra X.functionField B.left.functionField := finiteEtaleFunctionFieldAlgebra B
    let _ : Algebra B.left.functionField A.left.functionField :=
      finiteEtaleFunctionFieldAlgebra (FiniteEtale.mk f.left)
    IsScalarTower X.functionField B.left.functionField A.left.functionField := by
  intro hA hB hBnormal hconn hrel algA algB algRel
  have : IsIntegral ((Functor.id Scheme).obj A.left) := hA
  have : IsIntegral ((Functor.id Scheme).obj B.left) := hB
  have : IsIntegral ((Functor.fromPUnit X).obj A.right) := inferInstanceAs (IsIntegral X)
  have : IsIntegral ((Functor.fromPUnit X).obj B.right) := inferInstanceAs (IsIntegral X)
  apply IsScalarTower.of_algebraMap_eq'
  change A.hom.functionFieldMap (finiteEtale_hom_denseRange_of_isConnected A) =
    (f.left.functionFieldMap (finiteEtale_hom_denseRange_of_isConnected
      (FiniteEtale.mk f.left))).comp
      (B.hom.functionFieldMap (finiteEtale_hom_denseRange_of_isConnected B))
  rw [functionFieldMap_comp_of_dense B.hom
    (finiteEtale_hom_denseRange_of_isConnected B) f.left
    (finiteEtale_hom_denseRange_of_isConnected (FiniteEtale.mk f.left))]
  congr 1
  exact (MorphismProperty.Over.w f).symm

end EtaleFundamentalGroups

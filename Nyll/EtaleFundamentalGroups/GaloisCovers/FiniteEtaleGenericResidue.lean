/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.FiniteEtale.FunctionField
public import Nyll.EtaleFundamentalGroups.LocalGeometry.HeightOne.ComponentFunctionField

/-!
# Generic residue fields of finite-etale covers

Finiteness of a dense function-field extension transports to the residue
fields at the source generic point.  In particular, the generic residue-field
extension of a connected finite-etale cover is finite-dimensional.
-/

@[expose] public section

noncomputable section

open CategoryTheory TopologicalSpace
open CategoryTheory.PreGaloisCategory
open AlgebraicGeometry

namespace AlgebraicGeometry.Scheme.Hom

universe u

variable {S T : Scheme.{u}}

/-- A finite-dimensional function-field extension induced by a dense
morphism remains finite-dimensional after identifying both function fields
with generic-point residue fields. -/
theorem finiteDimensional_genericResidueField_of_functionField
    [IsIntegral S] [IsIntegral T]
    (q : T ⟶ S) (hq : DenseRange q) :
    let : Algebra S.functionField T.functionField :=
      have : IsDominant q := ⟨hq⟩
      (AlgebraicGeometry.functionFieldMap q).toAlgebra
    FiniteDimensional S.functionField T.functionField →
    letI : Algebra (S.residueField (q (genericPoint T)))
        (T.residueField (genericPoint T)) :=
      (q.residueFieldMap (genericPoint T)).hom.toAlgebra
    FiniteDimensional (S.residueField (q (genericPoint T)))
      (T.residueField (genericPoint T)) := by
  intro sharedOwner1 hfinite
  let : FiniteDimensional S.functionField T.functionField := hfinite
  let : Algebra (S.residueField (q (genericPoint T)))
      (T.residueField (genericPoint T)) :=
    (q.residueFieldMap (genericPoint T)).hom.toAlgebra
  have : IsDominant q := ⟨hq⟩
  apply Module.Finite.of_equiv_equiv (genericResidueEquivOfDominant q) (genericResidueEquiv T)
  change (q.residueFieldMap (genericPoint T)).hom.comp
      (genericResidueEquivOfDominant q).toRingHom =
    (genericResidueEquiv T).toRingHom.comp (AlgebraicGeometry.functionFieldMap q)
  exact residueFieldMap_comp_genericResidueEquivOfDominant q

end AlgebraicGeometry.Scheme.Hom

namespace EtaleFundamentalGroups

universe u

/-- The residue-field extension at the generic point of a connected
finite-etale cover is finite-dimensional over the residue field of its image
in the base. -/
theorem finiteDimensional_genericResidueField_of_finiteEtale_isConnected
    {X : Scheme.{u}} [IsIntegral X] [IsNormalIntegral X]
    [IsLocallyNoetherian X]
    (Y : FiniteEtale X) [IsConnected Y] :
    let : IsIntegral Y.left :=
      isIntegral_left_of_isConnected_finiteEtale Y
    letI : Algebra (X.residueField (Y.hom (genericPoint Y.left)))
        (Y.left.residueField (genericPoint Y.left)) :=
      (Y.hom.residueFieldMap (genericPoint Y.left)).hom.toAlgebra
    FiniteDimensional (X.residueField (Y.hom (genericPoint Y.left)))
      (Y.left.residueField (genericPoint Y.left)) := by
  intro sharedOwner1
  let hY : DenseRange Y.hom :=
    finiteEtale_hom_denseRange_of_isConnected Y
  let : Algebra X.functionField Y.left.functionField :=
    finiteEtaleFunctionFieldAlgebra Y
  apply Scheme.Hom.finiteDimensional_genericResidueField_of_functionField
    (S := X) (T := Y.left) Y.hom hY
  exact finiteDimensional_functionField_of_finiteEtale_isConnected Y

end EtaleFundamentalGroups

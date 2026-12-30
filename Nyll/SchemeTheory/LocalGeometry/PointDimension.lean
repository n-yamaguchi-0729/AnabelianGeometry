/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.RingTheory.AlgebraicIndependent.Basic

public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.AlgebraicGeometry.Properties
public import Mathlib.AlgebraicGeometry.ResidueField
public import Mathlib.SetTheory.Cardinal.ENat
public import Mathlib.Topology.KrullDimension
import StacksFrontier.AlgebraicGeometry.Properties.AffineOpenSpectrum
import StacksFrontier.AlgebraicGeometry.Variety.Defs.Dimension.Formula
import StacksFrontier.AlgebraicGeometry.Variety.Defs.Dimension.NonemptyOpen
import StacksFrontier.AlgebraicGeometry.Variety.Defs.Dimension.Trdeg

/-!
# Dimension on open subschemes and at points

The local dimension of an irreducible scheme locally of finite type over
a field gives a lower bound for every nonempty open. The Stacks dimension
formula computes that same number at any chosen point.
-/

@[expose] public section

open CategoryTheory Topology

universe u

namespace AlgebraicGeometry

private theorem dimensionOnOpen {k : Type u} [Field k] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f] [IrreducibleSpace X]
    (U : X.Opens) (hne : (U : Set X).Nonempty) :
    topologicalKrullDim X = topologicalKrullDim ↥U := by
  obtain ⟨x, hx⟩ := hne
  refine le_antisymm ?_ (topologicalKrullDim_subspace_le X U)
  rw [topologicalKrullDim_eq_topologicalKrullDimAt_of_irreducible k X f x]
  exact (topologicalKrullDimAt_isLeast X x).2 ⟨U, hx, U.isOpen, rfl⟩

theorem topologicalKrullDim_eq_ringKrullDim_of_isAffineOpen_of_isIntegral
    {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of k))
    [IsIntegral X] [LocallyOfFiniteType f] {U : X.Opens} (hU : IsAffineOpen U)
    (hUne : (U : Set X).Nonempty) :
    topologicalKrullDim X = ringKrullDim Γ(X, U) :=
  (dimensionOnOpen f U hUne).trans hU.topologicalKrullDim_eq

theorem topologicalKrullDim_eq_of_iso_opens
    {k : Type u} [Field k] {X Y : Scheme.{u}} (fX : X ⟶ Spec (.of k)) (fY : Y ⟶ Spec (.of k))
    [LocallyOfFiniteType fX] [LocallyOfFiniteType fY] [IsIntegral X] [IsIntegral Y]
    (U : X.Opens) (U' : Y.Opens) (hU : (U : Set X).Nonempty) (e : (U : Scheme.{u}) ≅ (U' :
        Scheme.{u})) :
    topologicalKrullDim ↥X = topologicalKrullDim ↥Y := by
  obtain ⟨x, hx⟩ := hU
  let y : U' := e.hom ⟨x, hx⟩
  exact (dimensionOnOpen fX U ⟨x, hx⟩).trans
    ((IsHomeomorph.topologicalKrullDim_eq _ e.hom.homeomorph.isHomeomorph).trans
      (dimensionOnOpen fY U' ⟨y.val, y.property⟩).symm)

theorem ringKrullDim_stalk_add_residueTrdeg {k : Type u} [Field k] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f] [IrreducibleSpace X] (x : X) :
    let : Algebra k (X.residueField x) :=
      ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop ≫ X.Γevaluation x).hom.toAlgebra
    ringKrullDim (X.presheaf.stalk x) +
      (Cardinal.toENat (Algebra.trdeg k (X.residueField x)) : WithBot ℕ∞) =
      topologicalKrullDim X := by
  intro alg
  rw [add_comm, topologicalKrullDim_eq_topologicalKrullDimAt_of_irreducible k X f x]
  exact (topologicalKrullDimAt_eq_trdeg_add_krullDim_stalk k X f x).symm

theorem toENat_trdeg_residueField_eq_topologicalKrullDim_closure
    {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f] (x : X) :
    let : Algebra k (X.residueField x) :=
      ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop ≫ X.presheaf.germ ⊤ x trivial ≫
        X.residue x).hom.toAlgebra
    (Cardinal.toENat (Algebra.trdeg k (X.residueField x)) : WithBot ℕ∞) =
      topologicalKrullDim ↥(closure ({x} : Set X)) :=
  (topologicalKrullDim_closure_singleton_eq_trdeg k X f x).symm

theorem ringKrullDim_stalk_add_topologicalKrullDim_closure_of_isIntegral
    {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of k))
    [IsIntegral X] [LocallyOfFiniteType f] (x : X) :
    ringKrullDim (X.presheaf.stalk x) + topologicalKrullDim ↥(closure ({x} : Set X)) =
      topologicalKrullDim X := by
  rw [← toENat_trdeg_residueField_eq_topologicalKrullDim_closure f x]
  exact ringKrullDim_stalk_add_residueTrdeg f x

end AlgebraicGeometry

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
public import Nyll.SchemeTheory.LocalGeometry.PointDimension
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.SetTheory.Cardinal.ENat
import StacksFrontier.AlgebraicGeometry.Morphisms.QuasiFinite.ResidueField
import StacksFrontier.AlgebraicGeometry.Variety.Defs.Dimension.ResidueField
import StacksFrontier.RingTheory.RegularLocalRing.Basic

/-!
# Stalk dimension under a locally quasi-finite endomorphism

The residue field extension at any point is finite since the fibres are
discrete. Subtract its common transcendence degree from the dimension
formula at the two points on the same irreducible scheme.
-/

@[expose] public section

open CategoryTheory Algebra

universe u

namespace AlgebraicGeometry

theorem ringKrullDim_stalk_eq_of_locallyQuasiFinite_endomorphism
    {k : Type u} [Field k] {X : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of k)}
    [LocallyOfFiniteType f] [IsIntegral X]
    (h : X ⟶ X) (hov : h ≫ f = f) [LocallyQuasiFinite h] (x : X) :
    ringKrullDim (X.presheaf.stalk x) = ringKrullDim (X.presheaf.stalk (h.base x)) := by
  have : LocallyOfFiniteType (h ≫ f) := hov.symm ▸ ‹LocallyOfFiniteType f›
  have := locallyOfFiniteType_of_comp h f
  let γ := (Scheme.ΓSpecIso (.of k)).inv
  let : Algebra k (X.residueField x) := (γ ≫ f.appTop ≫ X.Γevaluation x).hom.toAlgebra
  let : Algebra k (X.residueField (h x)) :=
    (γ ≫ f.appTop ≫ X.Γevaluation (h x)).hom.toAlgebra
  let : Algebra (X.residueField (h x)) (X.residueField x) := (h.residueFieldMap x).hom.toAlgebra
  have : IsScalarTower k (X.residueField (h x)) (X.residueField x) := by
    apply IsScalarTower.of_algebraMap_eq'
    have w : (γ ≫ f.appTop ≫ X.Γevaluation (h x)) ≫ h.residueFieldMap x =
        γ ≫ f.appTop ≫ X.Γevaluation x := by
      rw [Category.assoc, Category.assoc, Scheme.Γevaluation_naturality,
        ← Category.assoc f.appTop, ← Scheme.Hom.comp_appTop, hov]
    exact (congrArg CommRingCat.Hom.hom w).symm
  have : Module.Finite (X.residueField (h x)) (X.residueField x) :=
    (isClosed_asFiber_iff_finite_residueField h x).mp isClosed_singleton
  have same := trdeg_add_eq k (X.residueField (h x)) (A := X.residueField x)
  rw [trdeg_eq_zero (R := X.residueField (h x)) (A := X.residueField x), add_zero] at same
  have : FinTrdeg k (X.residueField x) := residueField_finTrdeg k f x
  obtain ⟨n, hn⟩ := Cardinal.lt_aleph0.mp (trdeg_lt_aleph0 k (X.residueField x))
  have e := (ringKrullDim_stalk_add_residueTrdeg f x).trans
    (ringKrullDim_stalk_add_residueTrdeg f (h x)).symm
  simp only [same, hn, Cardinal.toENat_nat, WithBot.coe_natCast] at e
  exact ENat.WithBot.add_natCast_cancel.mp e

theorem ringKrullDim_stalk_eq_of_isFinite_endomorphism
    {k : Type u} [Field k] {X : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of k)}
    [LocallyOfFiniteType f] [IsIntegral X]
    (h : X ⟶ X) (hov : h ≫ f = f) [IsFinite h] (x : X) :
    ringKrullDim (X.presheaf.stalk x) = ringKrullDim (X.presheaf.stalk (h.base x)) :=
  ringKrullDim_stalk_eq_of_locallyQuasiFinite_endomorphism h hov x

end AlgebraicGeometry

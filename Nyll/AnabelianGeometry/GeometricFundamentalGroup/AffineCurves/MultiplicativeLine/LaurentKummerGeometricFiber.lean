/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.GeometricFundamentalGroup.AffineCurves.MultiplicativeLine.LaurentKummerFiber
public import Nyll.AnabelianGeometry.GeometricFundamentalGroup.AffineCurves.MultiplicativeLine.LaurentKummerCovers
public import Mathlib.AlgebraicGeometry.GammaSpecAdjunction
public import Nyll.EtaleFundamentalGroups.GeometricFiber.FundamentalGroup
public import Nyll.SchemeTheory.FiniteEtale.Basic

/-!
# The geometric fibre of the actual Laurent Kummer cover

The quotient-algebra description is compared with scheme morphisms using
full faithfulness of Spec, and then with the existing geometric fibre
functor. Consequently the actual finite-etale fibre is equivalent to the
set of roots of its defining Kummer equation.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale Polynomial

namespace AnabelianGeometry.GeometricFundamentalGroup

universe u
variable {K : Type u} [Field K] {L : Type u} [Field L] [Algebra K L]

/-- The geometric Laurent point determined by a nonzero scalar. -/
def laurentKummerPoint (a : Kˣ) : Spec (.of L) ⟶ Spec (.of (LaurentPolynomial K)) :=
  Spec.map (CommRingCat.ofHom (laurentScalarEvaluation (L := L) a))

/-- Scheme-valued points above the specified Laurent point. -/
def LaurentKummerSchemeFiber (n : ℕ) (a : Kˣ) :=
  {f : Spec (.of L) ⟶ Spec (.of (LaurentKummerAlgebra K n)) //
    f ≫ laurentKummerProjection K n = laurentKummerPoint (L := L) a}

/-- The affine scheme fibre points are exactly the previously constructed algebra points. -/
def laurentKummerSchemeFiberEquiv (n : ℕ) (a : Kˣ) :
    LaurentKummerSchemeFiber (L := L) n a ≃ LaurentKummerFiberHom (L := L) n a where
  toFun f := ⟨(Spec.preimage f.val).hom, by
    have h := congrArg (fun g : Spec (.of L) ⟶ Spec (.of (LaurentPolynomial K)) =>
      (Spec.preimage g).hom) f.property
    simpa only [laurentKummerProjection, laurentKummerPoint, Spec.preimage_comp,
      Spec.preimage_map, CommRingCat.hom_comp, CommRingCat.hom_ofHom] using h⟩
  invFun f := ⟨Spec.map (CommRingCat.ofHom f.val), by
    change Spec.map (CommRingCat.ofHom f.val) ≫
      Spec.map (CommRingCat.ofHom (AdjoinRoot.of _)) =
        Spec.map (CommRingCat.ofHom (laurentScalarEvaluation a))
    rw [← Spec.map_comp]
    exact congrArg (fun g : LaurentPolynomial K →+* L => Spec.map (CommRingCat.ofHom g))
      f.property⟩
  left_inv f := by
    apply Subtype.ext
    exact Spec.map_preimage f.val
  right_inv f := by
    apply Subtype.ext
    exact congrArg (fun g : CommRingCat.of (LaurentKummerAlgebra K n) ⟶ CommRingCat.of L =>
      g.hom) (Spec.preimage_map (CommRingCat.ofHom f.val))

/-- Compare the actual geometric fibre functor with its scheme-valued points. -/
def laurentKummerGeometricFiberEquivScheme [CharZero K] [IsSepClosed L]
    (n : ℕ) (hn : 0 < n) (a : Kˣ) :
    (fiber (laurentKummerPoint (L := L) a)).obj (laurentKummerCover K n hn) ≃
      LaurentKummerSchemeFiber (L := L) n a :=
  (fiberObjEquivHom (laurentKummerPoint (L := L) a) (laurentKummerCover K n hn)).trans
    { toFun := fun f => ⟨f.left, Over.w f⟩
      invFun := fun f => Over.homMk f.val f.property
      left_inv := fun f => by apply Over.OverMorphism.ext; rfl
      right_inv := fun f => by apply Subtype.ext; rfl }

/-- The actual geometric fibre of the named finite-etale cover consists
precisely of the roots of its Kummer equation. -/
def laurentKummerGeometricFiberEquivRoots [CharZero K] [IsSepClosed L]
    (n : ℕ) (hn : 0 < n) (a : Kˣ) :
    (fiber (laurentKummerPoint (L := L) a)).obj (laurentKummerCover K n hn) ≃
      {r : L // r ^ n = algebraMap K L (a : K)} :=
  ((laurentKummerGeometricFiberEquivScheme n hn a).trans
    (laurentKummerSchemeFiberEquiv n a)).trans (laurentKummerFiberEquivRoots n a)

end AnabelianGeometry.GeometricFundamentalGroup

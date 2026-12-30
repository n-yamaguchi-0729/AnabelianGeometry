/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleCohomology.Classical.ConstantCoefficientUnit
public import Nyll.EtaleCohomology.Classical.Etale
public import Nyll.EtaleCohomology.Classical.ModuleCohomology
public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Linear
public import Mathlib.AlgebraicGeometry.Sites.AffineEtale
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
public import Mathlib.CategoryTheory.Linear.FunctorCategory
public import Mathlib.CategoryTheory.Sites.Abelian
public import Mathlib.CategoryTheory.Sites.ConstantSheaf
public import Mathlib.LinearAlgebra.BilinearMap

/-!
# Yoneda cup products on actual étale cohomology

The actual constant regular module sheaf supplies the first coefficient.
Yoneda composition in the native module-sheaf category and the proved
constant-source Ext comparison give a bilinear product on the existing
classical étale cohomology groups, for every scheme and coefficient ring.
Its unit, associativity and naturality retain the original coefficient maps.

This constructs the constant-coefficient cohomology algebra and its action
on cohomology with arbitrary module coefficients. It does not assert curve
duality, graded commutativity or the cohomological Künneth theorem.
-/

@[expose] public section

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Limits Abelian

namespace EtaleCohomology

variable (X : Scheme.{u}) (R : Type u) [CommRing R]

/-- Transport a bilinear map along linear equivalences in both arguments and the target. -/
def transportBilinear {A B C X Y Z : Type*}
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    [Module R A] [Module R B] [Module R C] [Module R X] [Module R Y] [Module R Z]
    (i : A ≃ₗ[R] X) (j : B ≃ₗ[R] Y) (k : C ≃ₗ[R] Z)
    (p : A →ₗ[R] B →ₗ[R] C) : X →ₗ[R] Y →ₗ[R] Z :=
  (p.compl₁₂ i.symm.toLinearMap j.symm.toLinearMap).compr₂ₛₗ k.toLinearMap

/-- The Yoneda cup action of actual constant-coefficient étale cohomology
on the cohomology of the given module sheaf. -/
def etaleCohomologyCup
    (F : Sheaf X.smallEtaleTopology (ModuleCat.{u} R))
    (a b c : ℕ) (h : a + b = c) :
    etaleCohomology X R
      ((constantSheaf X.smallEtaleTopology (ModuleCat.{u} R)).obj (ModuleCat.of R R)) a →ₗ[R]
      etaleCohomology X R F b →ₗ[R] etaleCohomology X R F c :=
  let K₀ := (constantSheaf X.smallEtaleTopology (ModuleCat.{u} R)).obj (ModuleCat.of R R)
  transportBilinear R
    (etaleConstantModuleExtCohomologyEquiv X R K₀ a)
    (etaleConstantModuleExtCohomologyEquiv X R F b)
    (etaleConstantModuleExtCohomologyEquiv X R F c)
    (Ext.bilinearCompOfLinear R K₀ K₀ F a b c h)

theorem etaleCohomologyCup_apply
    (F : Sheaf X.smallEtaleTopology (ModuleCat.{u} R))
    (a b c : ℕ) (h : a + b = c)
    (x : etaleCohomology X R
      ((constantSheaf X.smallEtaleTopology (ModuleCat.{u} R)).obj (ModuleCat.of R R))
      a) (y : etaleCohomology X R F b) :
    etaleCohomologyCup X R F a b c h x y =
      etaleConstantModuleExtCohomologyEquiv X R F c
        (((etaleConstantModuleExtCohomologyEquiv X R
          ((constantSheaf X.smallEtaleTopology (ModuleCat.{u} R)).obj (ModuleCat.of R R))
          a).symm x).comp
          ((etaleConstantModuleExtCohomologyEquiv X R F b).symm y) h) := rfl

/-- The identity of the actual constant coefficient sheaf gives the
degree-zero cup unit. -/
def etaleCohomologyCupUnit : etaleCohomology X R
      ((constantSheaf X.smallEtaleTopology (ModuleCat.{u} R)).obj (ModuleCat.of R R)) 0 :=
  etaleConstantModuleExtCohomologyEquiv X R
    ((constantSheaf X.smallEtaleTopology (ModuleCat.{u} R)).obj (ModuleCat.of R R)) 0
    (Ext.mk₀ (𝟙
      ((constantSheaf X.smallEtaleTopology (ModuleCat.{u} R)).obj (ModuleCat.of R R))))

section

variable {C : Type*} [Category* C] [Abelian C] [HasExt.{u} C] [Linear R C]
  {P Q : C} {M N : Type*} [AddCommGroup M] [AddCommGroup N] [Module R M] [Module R N] {n : ℕ}

private theorem transported_left_unit (i : Ext.{u} P P 0 ≃ₗ[R] M)
    (e : Ext.{u} P Q n ≃ₗ[R] N) (x : N) :
    e ((i.symm (i (Ext.mk₀ (𝟙 P)))).comp (e.symm x) (zero_add n)) = x := by
  rw [LinearEquiv.symm_apply_apply, Ext.mk₀_id_comp, LinearEquiv.apply_symm_apply]

private theorem transported_right_unit (i : Ext.{u} P P 0 ≃ₗ[R] M)
    (e : Ext.{u} P P n ≃ₗ[R] N) (x : N) :
    e ((e.symm x).comp (i.symm (i (Ext.mk₀ (𝟙 P)))) (add_zero n)) = x := by
  rw [LinearEquiv.symm_apply_apply, Ext.comp_mk₀_id, LinearEquiv.apply_symm_apply]

end

/-- The degree-zero unit acts as the identity on every coefficient sheaf. -/
theorem etaleCohomologyCup_unit_left
    (F : Sheaf X.smallEtaleTopology (ModuleCat.{u} R)) (n : ℕ)
    (x : etaleCohomology X R F n) :
    etaleCohomologyCup X R F 0 n n (zero_add n)
      (etaleCohomologyCupUnit X R) x = x := by
  let K₀ := (constantSheaf X.smallEtaleTopology (ModuleCat.{u} R)).obj (ModuleCat.of R R)
  rw [etaleCohomologyCup_apply]
  exact transported_left_unit R (etaleConstantModuleExtCohomologyEquiv X R K₀ 0)
    (etaleConstantModuleExtCohomologyEquiv X R F n) x

/-- Constant-coefficient cohomology has the same right unit. -/
theorem etaleCohomologyCup_unit_right (n : ℕ)
    (x : etaleCohomology X R
      ((constantSheaf X.smallEtaleTopology (ModuleCat.{u} R)).obj (ModuleCat.of R R)) n) :
    etaleCohomologyCup X R
      ((constantSheaf X.smallEtaleTopology (ModuleCat.{u} R)).obj (ModuleCat.of R R))
      n 0 n (add_zero n)
      x (etaleCohomologyCupUnit X R) = x := by
  let K₀ := (constantSheaf X.smallEtaleTopology (ModuleCat.{u} R)).obj (ModuleCat.of R R)
  rw [etaleCohomologyCup_apply]
  exact transported_right_unit R (etaleConstantModuleExtCohomologyEquiv X R K₀ 0)
    (etaleConstantModuleExtCohomologyEquiv X R K₀ n) x

private theorem constantExtCohomologyEquiv_symm_naturality
    {F G : Sheaf X.smallEtaleTopology (ModuleCat.{u} R)} (f : F ⟶ G)
    (n : ℕ) (x : etaleCohomology X R F n) :
    (etaleConstantModuleExtCohomologyEquiv X R G n).symm
        (Classical.cohomologyMap f n x) =
      ((etaleConstantModuleExtCohomologyEquiv X R F n).symm x).comp
        (Ext.mk₀ f) (add_zero n) := by
  let e := etaleConstantModuleExtCohomologyEquiv X R F n
  apply (etaleConstantModuleExtCohomologyEquiv X R G n).symm_apply_eq.mpr
  exact (congrArg (Classical.cohomologyMap f n) (e.apply_symm_apply x).symm).trans
    (etaleConstantModuleExtCohomologyEquiv_naturality X R f n (e.symm x)).symm

/-- The cup action commutes with the map on actual cohomology induced by
the original coefficient morphism. -/
theorem etaleCohomologyCup_naturality
    {F G : Sheaf X.smallEtaleTopology (ModuleCat.{u} R)} (f : F ⟶ G)
    (a b c : ℕ) (h : a + b = c)
    (x : etaleCohomology X R
      ((constantSheaf X.smallEtaleTopology (ModuleCat.{u} R)).obj (ModuleCat.of R R))
      a) (y : etaleCohomology X R F b) :
    Classical.cohomologyMap f c (etaleCohomologyCup X R F a b c h x y) =
      etaleCohomologyCup X R G a b c h x (Classical.cohomologyMap f b y) := by
  let K₀ := (constantSheaf X.smallEtaleTopology (ModuleCat.{u} R)).obj (ModuleCat.of R R)
  let α := (etaleConstantModuleExtCohomologyEquiv X R K₀ a).symm x
  let β := (etaleConstantModuleExtCohomologyEquiv X R F b).symm y
  let e := etaleConstantModuleExtCohomologyEquiv X R G c
  have hn := etaleConstantModuleExtCohomologyEquiv_naturality X R f c (α.comp β h)
  have hb := constantExtCohomologyEquiv_symm_naturality X R f b y
  refine (congrArg (Classical.cohomologyMap f c)
    (etaleCohomologyCup_apply X R F a b c h x y)).trans (hn.symm.trans ?_)
  refine (congrArg e (Ext.comp_assoc_of_third_deg_zero α β (Ext.mk₀ f) h)).trans ?_
  exact (congrArg (fun w : Ext.{u} K₀ G b => e (α.comp w h)) hb.symm).trans
    (etaleCohomologyCup_apply X R G a b c h x _).symm

end EtaleCohomology

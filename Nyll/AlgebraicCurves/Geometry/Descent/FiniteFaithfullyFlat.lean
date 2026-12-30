/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
public import Mathlib.AlgebraicGeometry.Morphisms.RingHomProperties
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.CategoryTheory.Limits.Shapes.Equalizers
public import Mathlib.RingTheory.Etale.Basic
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
public import Mathlib.RingTheory.RingHom.Flat
public import Mathlib.RingTheory.RingHom.Finite
public import Mathlib.RingTheory.RingHom.FinitePresentation
public import Mathlib.Tactic.CategoryTheory.Reassoc
public import Nyll.AlgebraicCurves.Geometry.Descent.DescentAction
public import Nyll.AlgebraicCurves.Geometry.Schemes.Quotients.QuotientFiniteLocallyFreeEquivalenceRelation
public import Nyll.AlgebraicCurves.Geometry.Descent.DescentActionEffectivePullback

public import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
public import Mathlib.RingTheory.FinitePresentation

/-! # Effective descent for finite locally free maps

The action graph gives the kernel pair of its orbit quotient. The
structure map is constant on that pair and hence descends. Affine
neighbourhoods are needed only for the individual orbits.
-/

open CategoryTheory CategoryTheory.Limits

namespace AlgebraicGeometry.DescentAction

universe u

public theorem effective_of_finiteLocallyFree_orbits
    {S T X : Scheme.{u}} {s : T ⟶ S} [IsFinite s] [Flat s] [LocallyOfFinitePresentation s]
    {f : X ⟶ T} (D : DescentAction s f)
    (aff : ∀ x : X, ∃ U : X.Opens, IsAffineOpen U ∧
      ∀ r : ↥(Limits.pullback (f ≫ s) s), pullback.fst (f ≫ s) s r = x → D.act r ∈ U) :
    D.Effective := by
  let a := pullback.fst (f ≫ s) s
  have factor : D.involIso.hom ≫ a = D.act := D.invol_fst
  have : IsFinite D.act := factor ▸
    (inferInstanceAs (IsFinite (D.involIso.hom ≫ a)))
  have : Flat D.act := factor ▸
    (inferInstanceAs (Flat (D.involIso.hom ≫ a)))
  have : LocallyOfFinitePresentation D.act := factor ▸
    (inferInstanceAs (LocallyOfFinitePresentation (D.involIso.hom ≫ a)))
  obtain ⟨Y, p, rel, finite, flat, _, surj, kernel, ⟨colim⟩⟩ :=
    Scheme.exists_quotient_of_finiteLocallyFree_equivalenceRelation a D.act
      (fun _ _ => D.hom_ext) D.equivalence aff
  have coeq : a ≫ f ≫ s = D.act ≫ f ≫ s :=
    pullback.condition.trans (congrArg (· ≫ s) D.act_comp.symm)
  let F := Cofork.ofπ (f ≫ s) coeq
  have fac : p ≫ colim.desc F = f ≫ s := colim.fac F WalkingParallelPair.one
  obtain ⟨e, over, _, compat⟩ :=
    effective_of_isPullback_of_flat_surjective s D p rel kernel (colim.desc F) fac
  exact ⟨Y, colim.desc F, e, over, compat⟩

private theorem affine_orbits {S T X : Scheme.{u}} {s : T ⟶ S} [IsFinite s]
    {f : X ⟶ T} (D : DescentAction s f)
    (aff : ∀ F : Finset X, ∃ U : X.Opens, IsAffineOpen U ∧ ∀ x ∈ F, x ∈ U)
    (x : X) : ∃ U : X.Opens, IsAffineOpen U ∧
      ∀ r : ↥(Limits.pullback (f ≫ s) s), pullback.fst (f ≫ s) s r = x → D.act r ∈ U := by
  classical
  have orb := ((pullback.fst (f ≫ s) s).finite_preimage_singleton x).image D.act
  obtain ⟨U, affine, contains⟩ := aff orb.toFinset
  exact ⟨U, affine, fun r hr =>
    contains _ (orb.mem_toFinset.mpr ⟨r, Set.mem_singleton_iff.mpr hr, rfl⟩)⟩

private theorem algebra_cover (R B : Type u) [CommRing R] [CommRing B] [Algebra R B]
    [Module.Finite R B] [Algebra.FinitePresentation R B] [Module.FaithfullyFlat R B] :
    let s := Spec.map (CommRingCat.ofHom (algebraMap R B))
    IsFinite s ∧ Flat s ∧ LocallyOfFinitePresentation s := by
  exact ⟨(IsFinite.SpecMap_iff _).mpr (RingHom.finite_algebraMap.mpr inferInstance),
    ((flat_and_surjective_SpecMap_iff (CommRingCat.ofHom (algebraMap R B))).mpr
      (RingHom.faithfullyFlat_algebraMap_iff.mpr inferInstance)).1,
    (HasRingHomProperty.Spec_iff (P := @LocallyOfFinitePresentation)).mpr
      (RingHom.finitePresentation_algebraMap.mpr inferInstance)⟩

public theorem effective_of_finite_faithfullyFlat
    (R : Type u) [CommRing R] (R' : Type u) [CommRing R'] [Algebra R R'] [Module.Finite R R']
    [Algebra.FinitePresentation R R'] [Module.FaithfullyFlat R R']
    {X' : Scheme.{u}} {x' : X' ⟶ Spec (CommRingCat.of R')}
    (A : DescentAction (Spec.map (CommRingCat.ofHom (algebraMap R R'))) x')
    (haff : ∀ S : Finset X', ∃ U : X'.Opens, IsAffineOpen U ∧ ∀ x ∈ S, x ∈ U) :
    A.Effective := by
  obtain ⟨fin, flat, fp⟩ := algebra_cover R R'
  exact effective_of_finiteLocallyFree_orbits A (affine_orbits A haff)

public theorem effective_of_finiteEtale_of_forall_orbit
    (R : Type u) [CommRing R] (R' : Type u) [CommRing R'] [Algebra R R'] [Module.Finite R R']
    [Algebra.Etale R R'] [Module.FaithfullyFlat R R']
    {X' : Scheme.{u}} {x' : X' ⟶ Spec (CommRingCat.of R')}
    (A : DescentAction (Spec.map (CommRingCat.ofHom (algebraMap R R'))) x')
    (haff : ∀ x : X', ∃ U : X'.Opens, IsAffineOpen U ∧
      ∀ r : ↑(pullback (x' ≫ Spec.map (CommRingCat.ofHom (algebraMap R R'))) (Spec.map
        (CommRingCat.ofHom (algebraMap R R')))),
        (pullback.fst (x' ≫ Spec.map (CommRingCat.ofHom (algebraMap R R'))) (Spec.map
          (CommRingCat.ofHom (algebraMap R R')))) r = x → A.act r ∈ U) :
    A.Effective := by
  obtain ⟨fin, flat, fp⟩ := algebra_cover R R'
  exact effective_of_finiteLocallyFree_orbits A haff

public theorem effective_of_finiteEtale
    (R : Type u) [CommRing R] (R' : Type u) [CommRing R'] [Algebra R R'] [Module.Finite R R']
    [Algebra.Etale R R'] [Module.FaithfullyFlat R R']
    {X' : Scheme.{u}} {x' : X' ⟶ Spec (CommRingCat.of R')}
    (A : DescentAction (Spec.map (CommRingCat.ofHom (algebraMap R R'))) x')
    (haff : ∀ S : Finset X', ∃ U : X'.Opens, IsAffineOpen U ∧ ∀ x ∈ S, x ∈ U) :
    A.Effective := by
  exact effective_of_finite_faithfullyFlat R R' A haff

public theorem effective_of_finite_fieldExtension
    (K L : Type u) [Field K] [Field L] [Algebra K L] [Module.Finite K L]
    {X' : Scheme.{u}} {x' : X' ⟶ Spec (CommRingCat.of L)}
    (A : DescentAction (Spec.map (CommRingCat.ofHom (algebraMap K L))) x')
    (haff : ∀ S : Finset X', ∃ U : X'.Opens, IsAffineOpen U ∧ ∀ x ∈ S, x ∈ U) :
    A.Effective := by
  have : Algebra.FinitePresentation K L := Algebra.FinitePresentation.of_finiteType.mp inferInstance
  exact effective_of_finite_faithfullyFlat K L A haff

end AlgebraicGeometry.DescentAction

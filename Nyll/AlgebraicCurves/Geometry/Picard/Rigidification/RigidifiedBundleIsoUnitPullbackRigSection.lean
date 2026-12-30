/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Geometry.Picard.Functor.Functor
public import Nyll.AlgebraicCurves.Geometry.Picard.AlgebraicEquivalence.AlgEquivZeroCut
public import Nyll.SchemeTheory.Cohomology.Cech.TwoAffineOpenCover
public import Nyll.AlgebraicCurves.Cohomology.Cech.TwoChart.SectionsOf
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Pullback.InvertibleIsoUnitPullbackSquareZero
public import Mathlib.Util.WithWeakNamespace


/-!
# Relative Picard varieties and fibre cohomology

Construct a unit isomorphism of rigidified line bundles over a square-zero thickening from the
given pullback isomorphism.
-/

@[expose] public section

namespace AlgebraicGeometry.RelPicard.RigidifiedLineBundle

open CategoryTheory CategoryTheory.Limits NeronModelInfra

universe u

theorem nonempty_iso_unit_pullback_rigSection_of_squareZero_of_pullback_iso
    {R : Type u} [CommRing R] {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of R))
    (ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) c)
    {B : Type u} [CommRing B] [Algebra R B] (I : Ideal B) (hI : I ^ 2 = ⊥)
    (ι : SchemeHomOver
      (Spec.map (CommRingCat.ofHom (algebraMap R (B ⧸ I))))
      (Spec.map (CommRingCat.ofHom (algebraMap R B))))
    (hι : ι.val = Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)))
    (M : RigidifiedLineBundle c ε (Spec.map (CommRingCat.ofHom (algebraMap R (B ⧸ I)))))
    (L' : (pullback c (Spec.map (CommRingCat.ofHom (algebraMap R B)))).Modules)
    (hL' : Scheme.Modules.IsInvertible L')
    (isoL : Nonempty ((Scheme.Modules.pullback (baseChangeSnd c ι)).obj L' ≅ M.L)) :
    Nonempty
      ((Scheme.Modules.pullback (rigSection c (Spec.map (CommRingCat.ofHom
        (algebraMap R B))) ε)).obj L'
        ≅ SheafOfModules.unit (Spec (CommRingCat.of B)).ringCatSheaf) := by
  let σ := rigSection c (Spec.map (CommRingCat.ofHom (algebraMap R B))) ε
  let σ₀ := rigSection c (Spec.map (CommRingCat.ofHom (algebraMap R (B ⧸ I)))) ε
  refine Scheme.Modules.IsInvertible.nonempty_iso_unit_of_pullback_squareZero
    I hI ((Scheme.Modules.pullback σ).obj L') (hL'.pullback σ) ?_
  rw [← hι]
  obtain ⟨e₀⟩ := M.rigidified
  exact isoL.map fun e => Stacks.Cech.pullbackSquareIso (baseChangeSnd c ι) σ σ₀ ι.val
      (rigSection_baseChangeSnd c ε ι).symm L' ≪≫ (Scheme.Modules.pullback σ₀).mapIso e ≪≫ e₀


end AlgebraicGeometry.RelPicard.RigidifiedLineBundle

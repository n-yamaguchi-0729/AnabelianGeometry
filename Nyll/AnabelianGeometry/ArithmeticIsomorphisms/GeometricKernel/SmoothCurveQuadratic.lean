/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.GeometricFundamentalGroup.SmoothCurveCharacters
public import Nyll.EtaleFundamentalGroups.GeometricFiber.ArithmeticAlgebraicClosure
public import Nyll.GaloisCohomology.HilbertianFields.AbsoluteGalois.QuadraticGeometricImage

/-!
# Geometric subgroups detected by quadratic characters

A variant of the geometric recognition argument works over every
Hilbertian field of characteristic different from two. The proof uses
the finiteness of mod-two characters on connected finite étale covers
in place of a presentation of the geometric group.
-/

@[expose] public section

namespace AnabelianGeometry.ArithmeticIsomorphisms

open AnabelianGeometry.GeometricFundamentalGroup

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open ProCGroups ProCGroups.ProC ProCGroups.FiniteGeneration HilbertianFields


variable (k L : Type) [Field k] [Field L] [Algebra k L] [IsAlgClosure k L]
  (X : Scheme) [CompactSpace X] [QuasiSeparatedSpace X]
  (f : X ⟶ Spec (.of k))

variable [ConnectedSpace ↑(Limits.pullback
    (Spec.map (CommRingCat.ofHom (algebraMap k L))) f)]
  {Ω : Type} [Field Ω] [IsSepClosed Ω] (xi : Spec (.of Ω) ⟶ Limits.pullback
    (Spec.map (CommRingCat.ofHom (algebraMap k L))) f)

local notation "geom" => fundamentalGroupHom (Limits.pullback.snd
  (Spec.map (CommRingCat.ofHom (algebraMap k L))) f) xi
local notation "arith" => arithmeticFundamentalGroupHom k (SeparableClosure k) f
  (xi ≫ Limits.pullback.snd
  (Spec.map (CommRingCat.ofHom (algebraMap k L))) f)


variable [SmoothOfRelativeDimension 1 f] [IsSeparated f] [QuasiCompact f]

omit [CompactSpace X] [QuasiSeparatedSpace X] in
/-- Finiteness of quadratic characters on open normal subgroups
of the geometric fundamental group in characteristic different from two. -/
theorem finiteQuadraticCharacters_geometricFiber_of_smoothCurve (h2 : (2 : k) ≠ 0) :
    HasFiniteQuadraticCharactersOnOpenNormals (Aut (fiber xi)) := by
  have : IsAlgClosed L := IsAlgClosure.isAlgClosed k
  have hu : IsUnit ((2 : ℕ) : L) := by
    simpa only [Nat.cast_ofNat, map_ofNat] using (isUnit_iff_ne_zero.mpr h2).map (algebraMap k L)
  exact finite_primeCharacters_openNormal_of_smoothCurve
    (Limits.pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap k L))) f) 2 hu xi

/-- Over a Hilbertian field of characteristic different from two the
geometric image is the largest closed normal subgroup with finite
quadratic character groups on all its open normal subgroups. -/
theorem isGreatest_geometricImage_quadratic_of_smoothCurve
    (h : IsHilbertian k) (h2 : (2 : k) ≠ 0) :
    IsGreatest (closedNormalsWithFiniteQuadraticCharacters _)
      (geom).toMonoidHom.range := by
  obtain ⟨_, hs, he⟩ := arithmetic_exactSequence_of_isAlgClosure k L X f xi
  rw [← he]
  exact h.isGreatest_ker_of_finite_quadraticCharacters arith hs
    ((finiteQuadraticCharacters_geometricFiber_of_smoothCurve k L X f xi h2).ker_of_exact
      geom arith he)

/-- Quadratic recognition remains valid for arbitrary geometric
pro-`C` quotients, with no finite generation assumption. -/
theorem isGreatest_geometricProCImage_quadratic_of_smoothCurve
    (C : FiniteGroupClass.{1}) (h : IsHilbertian k) (h2 : (2 : k) ≠ 0) :
    IsGreatest (closedNormalsWithFiniteQuadraticCharacters _)
      (arithmeticProCGeometricMap C (arith).toMonoidHom.ker).toMonoidHom.range := by
  obtain ⟨_, hs, he⟩ := arithmetic_exactSequence_of_isAlgClosure k L X f xi
  exact h.isGreatest_geometricProC_of_finite_quadraticCharacters C arith hs
    ((finiteQuadraticCharacters_geometricFiber_of_smoothCurve k L X f xi h2).ker_of_exact
      geom arith he)

end AnabelianGeometry.ArithmeticIsomorphisms

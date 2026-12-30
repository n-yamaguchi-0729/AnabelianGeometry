/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.GeometricKernel.HilbertianBase
public import Nyll.GaloisCohomology.HilbertianFields.AbsoluteGalois.QuadraticGeometricImage
public import Nyll.GaloisCohomology.HilbertianFields.AbsoluteGalois.QuadraticTransport

/-!
# The geometric kernel via all finite Galois covers

Only finitely many quadratic characters are required on each open
normal subgroup of the geometric group. This hypothesis is inherited
by geometric quotients.
-/

@[expose] public section

namespace AnabelianGeometry.ArithmeticIsomorphisms

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open ProCGroups ProCGroups.ProC ProCGroups.FiniteGeneration HilbertianFields

universe u

variable (k L : Type u) [Field k] [Field L] [Algebra k L] [IsSepClosure k L]
  (X : Scheme.{u}) [CompactSpace X] [QuasiSeparatedSpace X]
  (f : X ⟶ Spec (.of k))

variable [ConnectedSpace ↑(Limits.pullback
    (Spec.map (CommRingCat.ofHom (algebraMap k L))) f)]
  {Ω : Type u} [Field Ω] [IsSepClosed Ω] (xi : Spec (.of Ω) ⟶ Limits.pullback
    (Spec.map (CommRingCat.ofHom (algebraMap k L))) f)

local notation "geom" => fundamentalGroupHom (Limits.pullback.snd
  (Spec.map (CommRingCat.ofHom (algebraMap k L))) f) xi
local notation "arith" => arithmeticFundamentalGroupHom k L f (xi ≫ Limits.pullback.snd
  (Spec.map (CommRingCat.ofHom (algebraMap k L))) f)


variable [Field.FG k] [CharZero k]

/-- On the full étale fundamental group the image of the geometric term
is recognized by quadratic characters. -/
theorem isGreatest_geometricImage_of_finite_quadraticCharacters
    (h : HasFiniteQuadraticCharactersOnOpenNormals (Aut (fiber xi))) :
    IsGreatest (closedNormalsWithFiniteQuadraticCharacters _)
      (geom).toMonoidHom.range := by
  obtain ⟨_, hs, he⟩ := arithmetic_exactSequence_of_isSepClosure k L X f xi
  rw [← he]
  exact (isHilbertian_of_fg k).isGreatest_ker_of_finite_quadraticCharacters arith hs
    (h.ker_of_exact geom arith he)

/-- The same conclusion holds after an arbitrary geometric pro-C reduction. -/
theorem isGreatest_geometricProCImage_of_finite_quadraticCharacters
    (C : FiniteGroupClass.{u + 1})
    (h : HasFiniteQuadraticCharactersOnOpenNormals (Aut (fiber xi))) :
    IsGreatest (closedNormalsWithFiniteQuadraticCharacters _)
      (arithmeticProCGeometricMap C (arith).toMonoidHom.ker).toMonoidHom.range := by
  obtain ⟨_, hs, he⟩ := arithmetic_exactSequence_of_isSepClosure k L X f xi
  exact (isHilbertian_of_fg k).isGreatest_geometricProC_of_finite_quadraticCharacters
    C arith hs (h.ker_of_exact geom arith he)

end AnabelianGeometry.ArithmeticIsomorphisms

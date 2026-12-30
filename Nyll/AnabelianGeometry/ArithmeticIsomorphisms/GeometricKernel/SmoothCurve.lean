/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.GeometricKernel.HilbertianBase
public import Nyll.AnabelianGeometry.GeometricFundamentalGroup.ComplexMonodromy.GeometricFiber

/-!
# The intrinsic geometric subgroup of an arithmetic curve group

Tamagawa, *The Grothendieck conjecture for affine curves*, Proposition
(3.2). The two inputs are Hilbert irreducibility for finitely generated
fields of characteristic zero and finite generation of the geometric
fundamental group. Both are proved here for the indicated fields and
curves. The characterization does not require hyperbolicity or a
restriction on the prime divisors of the finite groups.
-/

@[expose] public section

namespace AnabelianGeometry.ArithmeticIsomorphisms

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open ProCGroups ProCGroups.ProC ProCGroups.FiniteGeneration HilbertianFields

open GeometricFundamentalGroup.ComplexMonodromy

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


variable [Field.FG k] [CharZero k] [SmoothOfRelativeDimension 1 f]

/-- In the full arithmetic étale fundamental group of a smooth
geometrically connected curve over a finitely generated extension of ℚ,
the geometric image is the greatest topologically finitely generated
closed normal subgroup. -/
theorem isGreatest_geometricImage_of_smoothCurve :
    IsGreatest (finitelyGeneratedClosedNormals _) (geom).toMonoidHom.range :=
  isGreatest_geometricImage_of_isHilbertian k L X f xi (isHilbertian_of_fg k)
    (topologicallyFinitelyGenerated_geometricFiber_of_fg k L f xi)

/-- **Tamagawa's characterization of the geometric subgroup** (Proposition
(3.2)). After taking the geometric pro-`C` quotient, the geometric group
is the greatest topologically finitely generated closed normal subgroup
of the arithmetic group. -/
theorem isGreatest_geometricProCImage_of_smoothCurve (C : FiniteGroupClass.{u + 1}) :
    IsGreatest (finitelyGeneratedClosedNormals _)
      (arithmeticProCGeometricMap C (arith).toMonoidHom.ker).toMonoidHom.range :=
  isGreatest_geometricProCImage_of_fg k L X f xi C
    (topologicallyFinitelyGenerated_geometricFiber_of_fg k L f xi)

end AnabelianGeometry.ArithmeticIsomorphisms

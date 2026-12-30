/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.HilbertianFields.AbsoluteGalois.GeometricQuotient
public import Nyll.GaloisCohomology.HilbertianFields.FunctionFields.FiniteType
public import Nyll.EtaleFundamentalGroups.GeometricFiber.ArithmeticExactSequence

/-!
# Intrinsic geometric images over a Hilbertian base

Apply the arithmetic exact sequence of the étale fundamental group with
its actual geometric and arithmetic maps. No choice of an abstract
extension or a splitting enters the statement.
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

/-- Every topologically finitely generated normal subgroup of the étale
fundamental group is contained in the geometric image. -/
theorem normal_le_geometricImage_of_isHilbertian (h : IsHilbertian k)
    {N : Subgroup (Aut (fiber (xi ≫ Limits.pullback.snd
      (Spec.map (CommRingCat.ofHom (algebraMap k L))) f)))} [N.Normal]
    (hg : TopologicallyFinitelyGenerated N) : N ≤ (geom).toMonoidHom.range := by
  obtain ⟨_, hs, he⟩ := arithmetic_exactSequence_of_isSepClosure k L X f xi
  rw [← he]
  exact le_ker_of_finitelyGenerated arith hs.denseRange
    (fun A hA => by
      have : A.Normal := hA.1
      exact h.normal_eq_bot_of_finitelyGenerated hA.2.2) hg

/-- For a topologically finitely generated geometric fundamental group the
actual geometric image is the largest such closed normal subgroup. -/
theorem isGreatest_geometricImage_of_isHilbertian (h : IsHilbertian k)
    (hg : TopologicallyFinitelyGenerated (Aut (fiber xi))) :
    IsGreatest (finitelyGeneratedClosedNormals _) (geom).toMonoidHom.range := by
  obtain ⟨_, hs, he⟩ := arithmetic_exactSequence_of_isSepClosure k L X f xi
  rw [← he]
  exact h.isGreatest_ker_of_sepClosure arith hs
    (finitelyGenerated_ker_of_exact geom arith (MonoidHom.mulExact_iff.mpr he) hg)

variable [Field.FG k] [CharZero k]

/-- For a finitely generated characteristic-zero field the upper bound in
Tamagawa's criterion holds with no finiteness hypothesis on the geometric
fundamental group. -/
theorem normal_le_geometricImage_of_fg
    {N : Subgroup (Aut (fiber (xi ≫ Limits.pullback.snd
      (Spec.map (CommRingCat.ofHom (algebraMap k L))) f)))} [N.Normal]
    (hg : TopologicallyFinitelyGenerated N) : N ≤ (geom).toMonoidHom.range :=
  normal_le_geometricImage_of_isHilbertian k L X f xi (isHilbertian_of_fg k) hg

/-- The geometric pro-C image is the greatest topologically finitely
generated closed normal subgroup as soon as the original geometric
fundamental group is topologically finitely generated.
See Tamagawa, Proposition (3.2). -/
theorem isGreatest_geometricProCImage_of_fg (C : FiniteGroupClass.{u + 1})
    (hg : TopologicallyFinitelyGenerated (Aut (fiber xi))) :
    IsGreatest (finitelyGeneratedClosedNormals _)
      (arithmeticProCGeometricMap C (arith).toMonoidHom.ker).toMonoidHom.range := by
  obtain ⟨_, hs, he⟩ := arithmetic_exactSequence_of_isSepClosure k L X f xi
  exact (isHilbertian_of_fg k).isGreatest_geometricProC C arith hs
    (finitelyGenerated_ker_of_exact geom arith (MonoidHom.mulExact_iff.mpr he) hg)

end AnabelianGeometry.ArithmeticIsomorphisms

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.GeometricKernel.HilbertianBase
public import Nyll.GaloisCohomology.HilbertianFields.AbsoluteGalois.ProPKernel
public import Nyll.ProCGroups.ProC.MaximalQuotients.NilpotentCharacters.ArithmeticKernel

/-!
# Geometric pro-p and pronilpotent images from mod-p characters

The geometric term may have arbitrary non-p quotients. Finiteness of
its mod-p character group suffices for the maximality assertion.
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

/-- The geometric pro-p image is the greatest topologically finitely
generated closed normal subgroup when the geometric fundamental group
has finitely many mod-p characters. -/
theorem isGreatest_geometricProPImage_of_finite_characters (p : ℕ) [Fact p.Prime]
    [Finite (Aut (fiber xi) →ₜ* Multiplicative (ZMod p))] :
    IsGreatest (finitelyGeneratedClosedNormals _)
      (arithmeticProCGeometricMap (FiniteGroupClass.pGroup p)
        (arith).toMonoidHom.ker).toMonoidHom.range := by
  obtain ⟨_, hs, he⟩ := arithmetic_exactSequence_of_isSepClosure k L X f xi
  rw [arithmeticProCGeometricMap_range_eq_ker]
  exact (isHilbertian_of_fg k).isGreatest_ker_of_sepClosure _
    (arithmeticProCProjection_surjective (FiniteGroupClass.pGroup p) arith hs)
    (finitelyGenerated_arithmeticProP_ker p geom arith he)

/-- The geometric pronilpotent image satisfies Tamagawa's maximality
conclusion if all the prime character ranks are uniformly bounded. -/
theorem isGreatest_geometricPronilpotentImage_of_bounded_characters
    (d : ℕ) (h : ∀ p : ℕ, p.Prime → Finite (Aut (fiber xi) →ₜ* Multiplicative (ZMod p)) ∧
      Nat.card (Aut (fiber xi) →ₜ* Multiplicative (ZMod p)) ≤ p ^ d) :
    IsGreatest (finitelyGeneratedClosedNormals _)
      (arithmeticProCGeometricMap FiniteGroupClass.nilpotent
        (arith).toMonoidHom.ker).toMonoidHom.range := by
  obtain ⟨_, hs, he⟩ := arithmetic_exactSequence_of_isSepClosure k L X f xi
  rw [arithmeticProCGeometricMap_range_eq_ker]
  exact (isHilbertian_of_fg k).isGreatest_ker_of_sepClosure _
    (arithmeticProCProjection_surjective FiniteGroupClass.nilpotent arith hs)
    (topologicallyFinitelyGenerated_arithmeticProCProjection_ker_of_nilpotent_characters
      geom arith he d h)

end AnabelianGeometry.ArithmeticIsomorphisms

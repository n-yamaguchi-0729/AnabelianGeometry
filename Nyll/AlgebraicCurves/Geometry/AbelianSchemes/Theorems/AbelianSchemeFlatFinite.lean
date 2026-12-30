/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Nyll.AbelianVarieties.Geometry.AbelianSchemeGeometricallyIntegral
public import Nyll.SchemeTheory.CategoryTheory.SchemeHomOver
public import Nyll.SchemeTheory.Fibers.Reduced
public import Nyll.SchemeTheory.GroupSchemes.RelativeGroupLaw.Basic
public import Nyll.SchemeTheory.GroupSchemes.RelativeGroupLaw.Kernel
public import Nyll.SchemeTheory.LocalGeometry.IntegralSmooth
public import Nyll.SchemeTheory.LocalGeometry.QuasiFiniteEndomorphism
public import Nyll.SchemeTheory.RingTheory.RegularLocal.RegularLocalRingQuotientNonZeroDivisorAscent

import StacksFrontier.AlgebraicGeometry.Variety.Smooth.RegularStalk
import StacksFrontier.RingTheory.Flat.MiracleFlatness
import StacksFrontier.RingTheory.RegularLocalRing.Basic

/-! # Flatness of locally quasi-finite endomorphisms of smooth schemes -/

@[expose] public section

universe u

open CategoryTheory AlgebraicGeometry NeronModelInfra

namespace GoodReductionJacobian

private theorem regularLocalFlat {R S : Type*} [CommRing R] [CommRing S]
    [IsRegularLocalRing R] [IsRegularLocalRing S] (φ : R →+* S) [IsLocalHom φ]
    (dim : ringKrullDim S = ringKrullDim R)
    (closed : ringKrullDim (S ⧸ (IsLocalRing.maximalIdeal R).map φ) = 0) : φ.Flat := by
  let : Algebra R S := φ.toAlgebra
  have : IsLocalHom (algebraMap R S) := inferInstanceAs (IsLocalHom φ)
  exact Stacks.Flatness.MiracleFlatness.solution (R := R) (S := S)
    (IsRegularLocalRing.isRegular_and_isRegularLocalRing_quotient_and_isMaximalCohenMacaulay S).2
    (dim.trans (by
      change ringKrullDim R = ringKrullDim R + ringKrullDim (S ⧸ (IsLocalRing.maximalIdeal R).map φ)
      rw [closed, add_zero]))

/-- At each point both local rings are regular. Quasi-finiteness preserves
the stalk dimension and gives a zero-dimensional closed fibre. -/
theorem flat_of_smooth_quasiFinite_endomorphism
    {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of k))
    [Smooth f] [PreconnectedSpace X] (h : X ⟶ X) (over : h ≫ f = f)
    [LocallyQuasiFinite h] : Flat h := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  refine Flat.of_stalkMap h fun x => ?_
  have : Nonempty X := ⟨x⟩
  have : IsIntegral X := isIntegral_of_smooth_of_preconnectedSpace f
  have regular (y : X) : IsRegularLocalRing (X.presheaf.stalk y) :=
    isRegularLocalRing_stalk_of_smooth_over_field f y
  have := regular x
  have := regular (h.base x)
  exact regularLocalFlat (h.stalkMap x).hom
    (ringKrullDim_stalk_eq_of_locallyQuasiFinite_endomorphism h over x)
    (LocallyQuasiFinite.ringKrullDim_stalk_quotient_eq_zero h x)

theorem AbelianSchemePropertyBundle.flat_of_isFinite
    (K : Type u) [Field K] {A : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of K)}
    (hA : AbelianSchemePropertyBundle K f) (β : SchemeHomOver f f) [IsFinite β.val] :
    Flat β.val := by
  have : IsIntegral A := hA.isIntegral_of_field
  have : Smooth f := hA.smooth
  exact flat_of_smooth_quasiFinite_endomorphism f β.val β.property

theorem RelativeGroupLaw.flat_schemeNsmul_of_locallyQuasiFinite_of_field
    {k : Type u} [Field k] {A : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of k)}
    [Smooth f] [PreconnectedSpace A]
    (G : RelativeGroupLaw k f) (n : ℕ) [LocallyQuasiFinite (G.schemeNsmul n)] :
    Flat (G.schemeNsmul n) :=
  flat_of_smooth_quasiFinite_endomorphism f _ (G.schemeNsmul_over n)

theorem RelativeGroupLaw.flat_schemeNsmul_of_isFinite_of_field
    {k : Type u} [Field k] {J : Scheme.{u}} {f : J ⟶ Spec (CommRingCat.of k)}
    (L : RelativeGroupLaw k f) (hJ : AbelianSchemePropertyBundle k f)
    (n : ℕ) (hfin : IsFinite (L.schemeNsmul n)) :
    Flat (L.schemeNsmul n) :=
  AbelianSchemePropertyBundle.flat_of_isFinite k hJ ⟨L.schemeNsmul n, L.schemeNsmul_over n⟩

end GoodReductionJacobian

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JacobianVarieties.Generalized.EffectiveDivisorRigidification
public import Nyll.JacobianVarieties.Generalized.NormalizedCartierTwistSection
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Sections.NonzeroSectionCartier
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Sections.SectionVanishingClosedSubscheme
public import Nyll.AlgebraicCurves.Geometry.Curves.GeometricGenusClosureComparison
public import Mathlib.Topology.JacobsonSpace

/-!
# Surjectivity of the concrete divisor map for every Cartier modulus

A closed point outside the actual Cartier support and the required two-chart cover
are supplied by the curve geometry. A normalized section of a sufficiently
large point twist gives a Cartier numerator. The full point-ideal decomposition
then supplies an actual function-field divisor representative.
-/

@[expose] public section

noncomputable section

universe u v

open AlgebraicGeometry CategoryTheory MonoidalCategory
open AlgebraicGeometry.GeneralizedJacobian
open AlgebraicGeometry.GeneralizedJacobian.RigidifiedLineBundle
open AlgebraicGeometry.Scheme.Modules

namespace AlgebraicCurve.CurveModel

attribute [local instance] CurveModel.isIntegral CurveModel.isProper CurveModel.smooth

variable {K : Type u} [Field K]
  {F : Type v} [Field F] [Algebra K F]
  (M : CurveModel K F) [GeometricallyIntegral M.toBase]
  (I : M.C.IdealSheafData) (hI : I.IsInvertible)

private theorem exists_divisor_class_preimage
    (L : RigidifiedLineBundle I.subschemeι) :
    ∃ E : (M.cartierModulus I hI).divAway,
      M.rigidifiedDivisorAwayHom I hI E = Additive.ofMul (classOf L) := by
  have hη : genericPoint M.C ∉ I.support := by
    have htop : I.stalkIdeal (genericPoint M.C) = ⊤ := by
      let J : Ideal M.C.functionField := I.stalkIdeal (genericPoint M.C)
      exact (Ideal.eq_bot_or_top J).resolve_left (hI.stalkIdeal_ne_bot (genericPoint M.C))
    exact (I.stalkIdeal_eq_top_iff_notMem_support (genericPoint M.C)).mp htop
  have : JacobsonSpace M.C := LocallyOfFiniteType.jacobsonSpace M.toBase
  obtain ⟨x, hxI, hxc⟩ := nonempty_inter_closedPoints
    (Z := (I.support.compl : Set M.C)) ⟨genericPoint M.C, hη⟩
      I.support.compl.isOpen.isLocallyClosed
  let Q₀ := Modulus.closedPointIdeal x hxc
  have hQ₀ : Q₀.IsInvertible := Modulus.closedPointIdeal_isInvertible M.toBase x hxc
  have : IsFinite (Q₀.subschemeι ≫ M.toBase) :=
    (Modulus.closedPointIdeal_finite_and_finrank M.toBase x hxc).1
  have : Nonempty Q₀.subscheme := by
    have hx : x ∈ (Q₀.support : Set M.C) :=
      (Modulus.mem_support_closedPointIdeal x x hxc).mpr rfl
    rw [← Q₀.range_subschemeι] at hx
    obtain ⟨z, _⟩ := hx
    exact ⟨z⟩
  have havoid (y : I.subscheme) : I.subschemeι y ∉ Q₀.support := by
    intro hy
    have hxy := (Modulus.mem_support_closedPointIdeal x (I.subschemeι y) hxc).mp hy
    apply hxI
    rw [← hxy, ← I.range_subschemeι]
    exact ⟨y, rfl⟩
  obtain ⟨𝒱⟩ := SmoothProperCurve.exists_twoAffineOpenCover_of_field K M.toBase
  obtain ⟨N, haQ, s, hs0, hs⟩ :=
    exists_nonzero_normalized_cartierTwistSection M.toBase 𝒱 I Q₀ hI hQ₀ havoid L
  let Q := Q₀ ^ (N + 1)
  have hQ : Q.IsInvertible := hQ₀.pow (N + 1)
  let P := ofInvertibleIdeal I.subschemeι Q hQ haQ
  let J := zeroSchemeIdeal s
  have hJ : J.IsInvertible :=
    (L.tensor P).isInvertible.isInvertible_zeroSchemeIdeal_of_ne_zero s hs0
  have haJ : ∀ y : I.subscheme, I.subschemeι.base y ∉ J.support :=
    normalizedSection_avoids (L.tensor P) s hs
  have hclass : classOf L = classOf (ofInvertibleIdeal I.subschemeι J hJ haJ) / classOf P := by
    apply eq_div_iff_mul_eq'.mpr
    exact (classOf_eq_iff (L.tensor P) (ofInvertibleIdeal I.subschemeι J hJ haJ)).mpr
      ⟨zeroDivisorIso (L.tensor P) s hs J hJ rfl haJ⟩
  let E : Divisor K F := (M.cartierModulus J hJ).toDivisor - (M.cartierModulus Q hQ).toDivisor
  have hEa : E ∈ (M.cartierModulus I hI).divAway :=
    (M.cartierModulus I hI).divAway.sub_mem
      (M.cartierModulus_toDivisor_mem_divAway I hI J hJ haJ)
      (M.cartierModulus_toDivisor_mem_divAway I hI Q hQ haQ)
  refine ⟨⟨E, hEa⟩, ?_⟩
  change M.rigidifiedDivisorHom I hI
    ((M.cartierModulus J hJ).toDivisor - (M.cartierModulus Q hQ).toDivisor) = _
  rw [map_sub, M.rigidifiedDivisorHom_cartierModulus I hI J hJ haJ,
    M.rigidifiedDivisorHom_cartierModulus I hI Q hQ haQ]
  exact congrArg Additive.ofMul hclass.symm

/-- Every actual compatible-isomorphism class is represented by a function-field
divisor away from the whole Cartier modulus, including the empty modulus.
No divisor representative, point outside the modulus, or chart cover is assumed. -/
theorem rigidifiedDivisorAwayHom_surjective :
    Function.Surjective (M.rigidifiedDivisorAwayHom I hI) := by
  intro z
  obtain ⟨L, hLz⟩ := Quotient.exists_rep (Additive.toMul z)
  obtain ⟨E, hE⟩ := exists_divisor_class_preimage M I hI L
  exact ⟨E, hE.trans (congrArg Additive.ofMul hLz)⟩

end AlgebraicCurve.CurveModel

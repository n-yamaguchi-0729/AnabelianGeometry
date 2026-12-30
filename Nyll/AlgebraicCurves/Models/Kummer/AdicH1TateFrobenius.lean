/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AbelianVarieties.Tate.PrimePower
public import Nyll.AbelianVarieties.Tate.Representation
public import Nyll.AlgebraicCurves.Divisors.ClassGroup.ClassGroup
public import Nyll.AlgebraicCurves.Divisors.Maps.Semilinear
public import Nyll.AlgebraicCurves.Geometry.Curves.SmoothProperCurveBase
public import Nyll.AlgebraicCurves.Models.Construction.Basic
public import Nyll.AlgebraicCurves.Models.ConstantExtension.SemilinearAction
public import Nyll.AlgebraicCurves.Models.Kummer.FiniteAdicH1
public import Nyll.AlgebraicCurves.Models.Kummer.ProperKummerFrobenius
public import Nyll.EtaleCohomology.Classical.Adic
public import Nyll.EtaleCohomology.Classical.RationalAdic
public import Nyll.EtaleCohomology.Frobenius.RationalAdic
public import Nyll.EtaleFundamentalGroups.Cohomology.AdicH1IsomorphismPullback
public import Nyll.SchemeTheory.Morphisms.FrobeniusBaseChange
public import Mathlib.Algebra.Category.Grp.Basic
public import Mathlib.Algebra.Module.LinearMap.End
public import Mathlib.AlgebraicGeometry.Properties
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.RingTheory.Finiteness.Basic
public import Mathlib.Logic.Function.Iterate

/-!
# Original Tate action and geometric Frobenius on classical adic H¹

The finite proper Kummer Frobenius formula passes through the existing
compatible roots coordinates, actual integral inverse limit, and original
rational tensor product. The comparison retains pullback by the specified
isomorphism from the curve model to the literal constant extension. No
arithmetic equivariance of the chosen primitive roots is assumed.
-/

@[expose] public section

noncomputable section

attribute [local instance] EtaleFundamentalGroups.Cohomology.smallEtaleHasExt

open AlgebraicGeometry CategoryTheory Limits
open EtaleCohomology EtaleCohomology.Classical EtaleFundamentalGroups.Cohomology
open scoped TensorProduct

namespace AlgebraicCurve.CurveModel

/-- Scalar extension preserves the proved intertwining square of the same linear equivalence. -/
private theorem linearEquiv_baseChange_intertwines
    {R : Type*} {S : Type*} {V : Type*} {W : Type*}
    [CommSemiring R] [Semiring S] [Algebra R S]
    [AddCommMonoid V] [Module R V] [AddCommMonoid W] [Module R W]
    (E : V ≃ₗ[R] W) (b : Module.End R V) (a : Module.End R W)
    (h : ∀ v : V, a (E v) = E (b v)) (x : TensorProduct R S V) :
    a.baseChange S (E.baseChange R S V W x) =
      E.baseChange R S V W (b.baseChange S x) := by
  have hm : a.comp E.toLinearMap = E.toLinearMap.comp b := LinearMap.ext h
  have hq := congrArg (fun t : V →ₗ[R] W => t.baseChange S) hm
  rw [LinearMap.baseChange_comp, LinearMap.baseChange_comp] at hq
  exact LinearMap.congr_fun hq x

private theorem linearEquiv_pow_intertwines
    {R V W : Type*} [CommSemiring R] [AddCommMonoid V] [Module R V]
    [AddCommMonoid W] [Module R W] (E : V ≃ₗ[R] W) (b : Module.End R V) (a : Module.End R W)
    (h : ∀ v, a (E v) = E (b v)) (m : ℕ) (x : V) : (a ^ m) (E x) = E ((b ^ m) x) := by
  have hs : Function.Semiconj E b a := fun v => (h v).symm
  simpa only [pow_apply_eq_iterate] using (hs.iterate_right m x).symm

private theorem trace_of_intertwining
    {R V W : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    [AddCommGroup W] [Module R W] (E : V ≃ₗ[R] W) (b : Module.End R V) (a : Module.End R W)
    (h : ∀ v, a (E v) = E (b v)) : LinearMap.trace R W a = LinearMap.trace R V b := by
  have he : E.conj b = a := LinearMap.ext fun y =>
    (h (E.symm y)).symm.trans (congrArg a (E.apply_symm_apply y))
  rw [← he, LinearMap.trace_conj']

variable {k K F : Type} [Field k] [Fintype k] [Field K] [IsAlgClosed K]
  [Algebra k K] [Algebra.IsAlgebraic k K]
  [Field F] [Algebra K F] [Algebra.EssFiniteType K F] [IsCurveOver K F]
  (M : CurveModel K F) (C : Scheme) [C.Over (Spec (.of k))]
  (e : M.C ≅ pullback (C ↘ Spec (.of k)) (SmoothProperCurve.specMap k K))
  (he : e.hom ≫ pullback.snd (C ↘ Spec (.of k))
    (SmoothProperCurve.specMap k K) = M.toBase)
  {Ω : Type} [Field Ω] [IsSepClosed Ω] (xi : Spec (.of Ω) ⟶ M.C)
  (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : IsUnit (ℓ : K))

local notation "Y" => pullback (C ↘ Spec (CommRingCat.of k)) (SmoothProperCurve.specMap k K)

/-- The original Kummer integral comparison transported by the actual
inverse scheme isomorphism to the literal constant extension. -/
def kummerTateEllAdicH1BaseChangeEquiv :
    TateModule ℓ (Pic0 K F) ≃ₗ[ℤ_[ℓ]] ellAdicCohomology Y ℓ 1 := by
  have : IsIntegral Y := IsIntegral.of_isIso e.hom
  exact (M.kummerTateEllAdicH1Equiv xi ℓ hℓ).trans
    (ellAdicH1PullbackEquiv ℓ e xi).symm

omit [Fintype k] [Algebra.IsAlgebraic k K] in
/-- Each projection keeps the specified inverse-morphism pullback of the
original finite Kummer comparison at Tate coordinate `n+1`. -/
theorem kummerTateEllAdicH1BaseChangeEquiv_projection
    (x : TateModule ℓ (Pic0 K F)) (n : ℕ) :
    ellAdicProjection Y ℓ 1 n (M.kummerTateEllAdicH1BaseChangeEquiv C e xi ℓ hℓ x) =
      finiteLevelCohomologyPullback ℓ e.inv n 1
        (M.kummerEllPowerCohomologyEquiv xi ℓ hℓ n
          ⟨x.val (n + 1), Pic0.mem_torsion.mpr (TateModule.torsion x (n + 1))⟩) := rfl

/-- The `q`-weighted inverse arithmetic operator on the original prime-power
Tate module, formed using its existing representation. -/
def kummerPic0TateFrobenius : Module.End ℤ_[ℓ] (TateModule ℓ (Pic0 K F)) :=
  (Fintype.card k) • TateModule.rep ℓ (Pic0 K F) (SemilinearAut K F)
    (M.constantSemilinearAction (C ↘ Spec (.of k)) e he
      (FiniteField.frobeniusAlgEquivOfAlgebraic k K))⁻¹

/-- The original integral Kummer equivalence intertwines native geometric
Frobenius and the actual weighted inverse arithmetic Tate operator. -/
theorem kummerTateEllAdicH1BaseChangeEquiv_frobenius (x : TateModule ℓ (Pic0 K F)) :
    finiteFieldFrobeniusEllAdicCohomology k K C ℓ 1
        (M.kummerTateEllAdicH1BaseChangeEquiv C e xi ℓ hℓ x) =
      M.kummerTateEllAdicH1BaseChangeEquiv C e xi ℓ hℓ
        (M.kummerPic0TateFrobenius C e he ℓ x) := by
  apply ellAdicCohomology_ext Y ℓ 1
  intro n
  let xn : Pic0.torsion K F (ℓ ^ (n + 1)) :=
    ⟨x.val (n + 1), Pic0.mem_torsion.mpr (TateModule.torsion x (n + 1))⟩
  exact M.kummerEllPowerCohomologyEquiv_geometricFrobenius C e he xi ℓ hℓ n xn

/-- Every integral Frobenius power is intertwined with the same original
Tate operator, including the retained coefficient twist. -/
theorem kummerTateEllAdicH1BaseChangeEquiv_frobenius_pow
    (m : ℕ) (x : TateModule ℓ (Pic0 K F)) :
    ((finiteFieldFrobeniusEllAdicCohomology k K C ℓ 1) ^ m)
        (M.kummerTateEllAdicH1BaseChangeEquiv C e xi ℓ hℓ x) =
      M.kummerTateEllAdicH1BaseChangeEquiv C e xi ℓ hℓ
        (((M.kummerPic0TateFrobenius C e he ℓ) ^ m) x) :=
  linearEquiv_pow_intertwines (M.kummerTateEllAdicH1BaseChangeEquiv C e xi ℓ hℓ) _ _
    (M.kummerTateEllAdicH1BaseChangeEquiv_frobenius C e he xi ℓ hℓ) m x

/-- The same actual base-change comparison on the original rational tensors. -/
def kummerTateRationalEllAdicH1BaseChangeEquiv :
    TensorProduct ℤ_[ℓ] ℚ_[ℓ] (TateModule ℓ (Pic0 K F)) ≃ₗ[ℚ_[ℓ]]
      rationalEllAdicCohomology ℓ Y 1 :=
  (M.kummerTateEllAdicH1BaseChangeEquiv C e xi ℓ hℓ).baseChange ℤ_[ℓ] ℚ_[ℓ]
    (TateModule ℓ (Pic0 K F)) (ellAdicCohomology Y ℓ 1)

/-- The rational Tate action is scalar extension of the original integral
weighted inverse arithmetic action. -/
def kummerPic0RationalTateFrobenius :
    Module.End ℚ_[ℓ] (TensorProduct ℤ_[ℓ] ℚ_[ℓ] (TateModule ℓ (Pic0 K F))) :=
  (M.kummerPic0TateFrobenius C e he ℓ).baseChange ℚ_[ℓ]

/-- Scalar extension preserves the actual Frobenius comparison on the
original rational cohomology and original rational Tate module. -/
theorem kummerTateRationalEllAdicH1BaseChangeEquiv_frobenius
    (x : TensorProduct ℤ_[ℓ] ℚ_[ℓ] (TateModule ℓ (Pic0 K F))) :
    finiteFieldFrobeniusRationalEllAdicCohomology k K C ℓ 1
        (M.kummerTateRationalEllAdicH1BaseChangeEquiv C e xi ℓ hℓ x) =
      M.kummerTateRationalEllAdicH1BaseChangeEquiv C e xi ℓ hℓ
        (M.kummerPic0RationalTateFrobenius C e he ℓ x) :=
  linearEquiv_baseChange_intertwines (R := ℤ_[ℓ]) (S := ℚ_[ℓ])
    (M.kummerTateEllAdicH1BaseChangeEquiv C e xi ℓ hℓ)
    (M.kummerPic0TateFrobenius C e he ℓ)
    (finiteFieldFrobeniusEllAdicCohomology k K C ℓ 1)
    (M.kummerTateEllAdicH1BaseChangeEquiv_frobenius C e he xi ℓ hℓ) x

/-- All rational Frobenius powers retain the same original Tate comparison. -/
theorem kummerTateRationalEllAdicH1BaseChangeEquiv_frobenius_pow
    (m : ℕ) (x : TensorProduct ℤ_[ℓ] ℚ_[ℓ] (TateModule ℓ (Pic0 K F))) :
    ((finiteFieldFrobeniusRationalEllAdicCohomology k K C ℓ 1) ^ m)
        (M.kummerTateRationalEllAdicH1BaseChangeEquiv C e xi ℓ hℓ x) =
      M.kummerTateRationalEllAdicH1BaseChangeEquiv C e xi ℓ hℓ
        (((M.kummerPic0RationalTateFrobenius C e he ℓ) ^ m) x) :=
  linearEquiv_pow_intertwines (M.kummerTateRationalEllAdicH1BaseChangeEquiv C e xi ℓ hℓ) _ _
    (M.kummerTateRationalEllAdicH1BaseChangeEquiv_frobenius C e he xi ℓ hℓ) m x

include xi hℓ in
/-- The traces of every original rational Frobenius power agree under the
proved Kummer comparison with the original rational Tate operator. -/
theorem trace_rationalEllAdicH1_frobenius_pow (m : ℕ) :
    LinearMap.trace ℚ_[ℓ] (rationalEllAdicCohomology ℓ Y 1)
        ((finiteFieldFrobeniusRationalEllAdicCohomology k K C ℓ 1) ^ m) =
      LinearMap.trace ℚ_[ℓ]
        (TensorProduct ℤ_[ℓ] ℚ_[ℓ] (TateModule ℓ (Pic0 K F)))
        ((M.kummerPic0RationalTateFrobenius C e he ℓ) ^ m) :=
  trace_of_intertwining (M.kummerTateRationalEllAdicH1BaseChangeEquiv C e xi ℓ hℓ) _ _
    (M.kummerTateRationalEllAdicH1BaseChangeEquiv_frobenius_pow C e he xi ℓ hℓ m)

omit [Fintype k] [Algebra.IsAlgebraic k K] [Algebra.EssFiniteType K F] in
include e xi hℓ in
/-- The original rational cohomology of the literal constant extension is finite-dimensional. -/
theorem finiteDimensional_rationalEllAdicH1_baseChange :
    FiniteDimensional ℚ_[ℓ] (rationalEllAdicCohomology ℓ Y 1) := by
  have : IsIntegral Y := IsIntegral.of_isIso e.hom
  have : FiniteDimensional ℚ_[ℓ] (rationalEllAdicCohomology ℓ M.C 1) :=
    M.finiteDimensional_rationalEllAdicH1 ℓ hℓ
  let E := rationalEllAdicH1PullbackEquiv ℓ e xi
  exact Module.Finite.of_surjective E.symm.toLinearMap E.symm.surjective

end AlgebraicCurve.CurveModel

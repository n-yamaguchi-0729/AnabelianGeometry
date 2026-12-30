/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Divisors.ClassGroup.ClassGroup
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Mathlib.RingTheory.Unramified.Field
public import Mathlib.FieldTheory.Relrank
public import Mathlib.FieldTheory.RatFunc.IntermediateField
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
public import Mathlib.RingTheory.Algebraic.Basic
public import Mathlib.RingTheory.Adjoin.Polynomial.Basic
public import Mathlib.FieldTheory.RatFunc.Degree
public import Mathlib.FieldTheory.Separable
public import Nyll.AlgebraicCurves.Places.Rational.InfinityArithmetic
public import Nyll.AlgebraicCurves.Places.ValuationRings.PlaceExtension
public import Nyll.AlgebraicCurves.Divisors.Maps.Maps
import Nyll.AlgebraicCurves.Places.Orders.OrdNegTranscendental
public import Nyll.AlgebraicCurves.FunctionFields.Extensions.FiniteSimpleExtensions
import Nyll.AlgebraicCurves.FunctionFields.Constants.MemRangeAlgebraMapIsAlgebraic
import Nyll.SchemeTheory.FunctionFields.MathlibFieldTheoryRatFuncImperfectionDegree

/-!
# Functions of order zero at every place are constant
-/

@[expose] public section

section ProofImplementation

namespace AlgebraicCurves.Places.Proofs.PlaceMemRangeAlgebraMapAllOrd
attribute [-instance]
  AlgebraicCurve.Place.instIsRankOneDiscreteWithZeroMultiplicativeIntAdicValuation
  AlgebraicCurve.Place.instIsTrivialOnWithZeroMultiplicativeIntAdicValuation
attribute [-simp] AlgebraicCurve.Place.congrEquiv_symm_apply
  AlgebraicCurve.RationalFunctionField.heightOneSpectrumOfIrreducible_asIdeal
  AlgebraicCurve.Place.congrRingEquiv_toValuationSubring AlgebraicCurve.Place.congrEquiv_apply
  AlgebraicCurve.Place.coe_comapSymmRingEquiv_apply
  AlgebraicCurve.RationalFunctionField.deg_placeOfPoint

open scoped IntermediateField
open Polynomial

namespace AlgebraicCurve
open _root_.AlgebraicCurve

section FieldTheory

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

/-- The algebra map from rational functions determined by a transcendental element. -/
noncomputable def ratFuncHom (y : F) (hy : Transcendental K y) : RatFunc K →ₐ[K] F :=
  K⟮y⟯.val.comp (RatFunc.algEquivOfTranscendental y hy).toAlgHom

theorem ratFuncHom_X (y : F) (hy : Transcendental K y) : ratFuncHom y hy RatFunc.X = y := by
  exact RatFunc.algEquivOfTranscendental_X y hy

theorem map_top_ratFuncHom (y : F) (hy : Transcendental K y) :
    (⊤ : IntermediateField K (RatFunc K)).map (ratFuncHom y hy) = K⟮y⟯ := by
  ext a
  constructor
  · rintro ⟨z, -, rfl⟩
    exact (RatFunc.algEquivOfTranscendental y hy z).property
  · intro ha
    let e := RatFunc.algEquivOfTranscendental y hy
    exact ⟨e.symm ⟨a, ha⟩, IntermediateField.mem_top, congrArg Subtype.val (e.apply_symm_apply _)⟩

theorem map_adjoin_X_pow_ratFuncHom (y : F) (hy : Transcendental K y) (m : ℕ) :
    K⟮(RatFunc.X : RatFunc K) ^ m⟯.map (ratFuncHom y hy) = K⟮y ^ m⟯ := by
  calc
    K⟮(RatFunc.X : RatFunc K) ^ m⟯.map (ratFuncHom y hy) =
        K⟮ratFuncHom y hy ((RatFunc.X : RatFunc K) ^ m)⟯ := by
      rw [IntermediateField.adjoin_map, Set.image_singleton]
    _ = K⟮y ^ m⟯ := congrArg (fun z : F => K⟮z⟯)
      ((map_pow _ _ _).trans (congrArg (· ^ m) (ratFuncHom_X y hy)))

theorem le_finrank_adjoin_of_pow_eq (y : F) (hy : Transcendental K y) [FiniteDimensional K⟮y⟯ F]
    (m : ℕ) {x : F} (hxy : y ^ m = x) : m ≤ Module.finrank K⟮x⟯ F := by
  subst hxy
  have hle : K⟮y ^ m⟯ ≤ K⟮y⟯ :=
    IntermediateField.adjoin_simple_le_iff.mpr (pow_mem (IntermediateField.mem_adjoin_simple_self
      K y) m)
  have hrel : IntermediateField.relfinrank K⟮y ^ m⟯ K⟮y⟯ = m := by
    rw [← map_adjoin_X_pow_ratFuncHom y hy m, ← map_top_ratFuncHom y hy,
      IntermediateField.relfinrank_map_map, IntermediateField.relfinrank_top_right,
      RatFunc.finrank_adjoin_X_pow]
  obtain rfl | hm := eq_or_ne m 0
  · exact Nat.zero_le _
  have hpos : 0 < Module.finrank K⟮y ^ m⟯ F := by
    rw [← IntermediateField.relfinrank_mul_finrank_top hle, hrel]
    exact Nat.mul_pos (Nat.pos_of_ne_zero hm) Module.finrank_pos
  apply Nat.le_of_dvd hpos
  simpa only [hrel] using IntermediateField.relfinrank_dvd_finrank_top_of_le hle

end FieldTheory

section R2

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

theorem transcendental_of_pow_eq {x y : F} {m : ℕ} (hx : Transcendental K x) (h : y ^ m = x) :
    Transcendental K y :=
  mt (fun hy => h ▸ hy.pow m) hx

namespace Place
open _root_.AlgebraicCurve.Place
end Place
open scoped _root_.AlgebraicCurve.Place in
theorem Place.mem_range_algebraMap_of_forall_ord_eq_zero_core [IsAlgClosed K]
    (hfin : ∀ z : F, Transcendental K z → FiniteDimensional K⟮z⟯ F)
    {x : F} (hx : ∀ v : Place K F, v.ord x = 0) : x ∈ (algebraMap K F).range := by
  classical
  by_contra hxK
  have hxt : Transcendental K x := fun halg =>
    hxK (_root_.AlgebraicCurve.mem_range_algebraMap_of_isAlgebraic halg)
  have := hfin x hxt
  obtain ⟨v, hv⟩ :=
    _root_.AlgebraicCurve.Place.exists_ord_neg_of_transcendental_of_finiteDimensional x hxt
  exact hv.ne (hx v)

end R2

end AlgebraicCurve

open _root_.AlgebraicCurve

theorem _root_.AlgebraicCurve.Place.mem_range_algebraMap_of_forall_ord_eq_zero_of_isAlgClosed
    {K F : Type*} [Field K] [Field F] [Algebra K F] [IsAlgClosed K] (j : F)
    (hj : Transcendental K j) [FiniteDimensional (IntermediateField.adjoin K ({j} : Set F)) F]
    {x : F} (hx : ∀ v : Place K F, v.ord x = 0) : x ∈ (algebraMap K F).range := by
  let _ := hj
  apply AlgebraicCurve.Place.mem_range_algebraMap_of_forall_ord_eq_zero_core (x := x) _ hx
  intro z hz
  exact AlgebraicCurve.finiteDimensional_adjoin_of_transcendental j hz
end AlgebraicCurves.Places.Proofs.PlaceMemRangeAlgebraMapAllOrd
end ProofImplementation

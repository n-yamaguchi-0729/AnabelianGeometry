/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.FieldTheory.RatFunc.IntermediateField
public import Mathlib.FieldTheory.RatFunc.Degree
public import StacksCore.FieldTheory.RatFunc.AsPolynomial
public import Mathlib.FieldTheory.RatFunc.Basic
public import Mathlib.FieldTheory.Relrank
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.FieldTheory.IntermediateField.Basic
public import Mathlib.Algebra.Field.Subfield.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.RingTheory.PowerBasis
public import Mathlib.Algebra.Polynomial.Expand
public import Mathlib.FieldTheory.Perfect
public import Mathlib.FieldTheory.Separable
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.ZMod.Defs
public import Mathlib.Tactic.Ring.RingNF
import StacksFrontier.FieldTheory.RatFuncIntDegree
import Mathlib.Algebra.Polynomial.AlgebraMap

/-!
# Indices of field embeddings and Frobenius on a rational function field
-/

@[expose] public section

noncomputable section

open Polynomial

section Bridges

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

theorem IntermediateField.finrank_toSubfield_eq (E : IntermediateField K L) :
    Module.finrank E.toSubfield L = Module.finrank E L :=
  (Subfield.relfinrank_top_right E.toSubfield).symm.trans
    (IntermediateField.relfinrank_top_right E)

theorem IntermediateField.aeval_mem_adjoin_singleton (y : L) (r : Polynomial K) :
    Polynomial.aeval y r ∈ IntermediateField.adjoin K {y} :=
  (IntermediateField.mem_adjoin_simple_iff K _).mpr ⟨r, 1, by rw [map_one, div_one]⟩

theorem finrank_fieldRange_algebraMap (K L : Type*) [Field K] [Field L] [Algebra K L] :
    Module.finrank (algebraMap K L).fieldRange L = Module.finrank K L := by
  rw [← IntermediateField.bot_toSubfield, IntermediateField.finrank_toSubfield_eq,
    IntermediateField.finrank_bot']

end Bridges

section Transport

/-- Compute the index of an image through the intermediate field given by the range.
The equality also holds for infinite degrees, whose finrank is zero. -/
theorem Subfield.finrank_map_mul_index {L M : Type*} [Field L] [Field M]
    (A : Subfield L) (f : L →+* M) :
    Module.finrank (A.map f) M = Module.finrank A L * Module.finrank f.fieldRange M := by
  have inside : A.map f ≤ f.fieldRange := by
    rintro _ ⟨a, _, rfl⟩
    exact f.mem_fieldRange_self a
  have relative : (A.map f).relfinrank f.fieldRange = Module.finrank A L := by
    rw [RingHom.fieldRange_eq_map, Subfield.relfinrank_map_map, Subfield.relfinrank_top_right]
  exact (Subfield.relfinrank_mul_finrank_top inside).symm.trans
    (congrArg (fun n => n * Module.finrank f.fieldRange M) relative)

/-- The index of a composite is the product of the indices of the two maps. -/
theorem RingHom.finrank_fieldRange_comp {L M N : Type*} [Field L] [Field M] [Field N]
    (g : M →+* N) (f : L →+* M) :
    Module.finrank (g.comp f).fieldRange N =
      Module.finrank f.fieldRange M * Module.finrank g.fieldRange N := by
  rw [← RingHom.map_fieldRange, Subfield.finrank_map_mul_index]

theorem Subfield.finrank_map_ringEquiv {F F' : Type*} [Field F] [Field F'] (A : Subfield F)
    (e : F ≃+* F') :
    Module.finrank (A.map (e : F →+* F')) F' = Module.finrank A F := by
  have onto : (e : F →+* F').fieldRange = ⊤ :=
    RingHom.fieldRange_eq_top_iff.mpr e.surjective
  rw [Subfield.finrank_map_mul_index, onto, ← Subfield.relfinrank_top_right (⊤ : Subfield F'),
    Subfield.relfinrank_self, mul_one]

variable {F F' : Type*} [Field F] [Field F'] (ℓ : ℕ) [Fact ℓ.Prime]

theorem map_fieldRange_frobenius [CharP F ℓ] [CharP F' ℓ] (e : F ≃+* F') :
    ((frobenius F ℓ).fieldRange).map (e : F →+* F') = (frobenius F' ℓ).fieldRange := by
  have natural : (e : F →+* F').comp (frobenius F ℓ) =
      (frobenius F' ℓ).comp (e : F →+* F') :=
    RingHom.ext fun x => map_pow e x ℓ
  have onto : (e : F →+* F').fieldRange = ⊤ :=
    RingHom.fieldRange_eq_top_iff.mpr e.surjective
  rw [RingHom.map_fieldRange, natural, ← RingHom.map_fieldRange, onto, Subfield.map_top]

theorem finrank_fieldRange_frobenius_eq_of_ringEquiv [CharP F ℓ] [CharP F' ℓ] (e : F ≃+* F') :
    Module.finrank (frobenius F ℓ).fieldRange F
      = Module.finrank (frobenius F' ℓ).fieldRange F' := by
  exact (Subfield.finrank_map_ringEquiv (frobenius F ℓ).fieldRange e).symm.trans
    (congrArg (fun A : Subfield F' => Module.finrank A F') (map_fieldRange_frobenius ℓ e))

end Transport

section Engine

variable (K F : Type*) [Field K] [Field F] [Algebra K F]
variable (ℓ : ℕ) [Fact ℓ.Prime] [CharP K ℓ] [CharP F ℓ]

theorem finrank_fieldRange_frobenius_eq_of_finiteDimensional [FiniteDimensional K F] :
    Module.finrank (frobenius F ℓ).fieldRange F
      = Module.finrank (frobenius K ℓ).fieldRange K := by
  let i : K →+* F := algebraMap K F
  have square : (frobenius F ℓ).comp i = i.comp (frobenius K ℓ) :=
    RingHom.ext fun x => (map_pow i x ℓ).symm
  have cancel : 0 < Module.finrank i.fieldRange F := by
    change 0 < Module.finrank (algebraMap K F).fieldRange F
    rw [finrank_fieldRange_algebraMap]
    exact Module.finrank_pos
  apply Nat.eq_of_mul_eq_mul_left cancel
  calc
    _ = Module.finrank ((frobenius F ℓ).comp i).fieldRange F :=
      (RingHom.finrank_fieldRange_comp (frobenius F ℓ) i).symm
    _ = _ := by rw [square, RingHom.finrank_fieldRange_comp, mul_comm]

theorem finrank_fieldRange_frobenius_eq_of_isSeparable [FiniteDimensional K F]
    [Algebra.IsSeparable K F] :
    Module.finrank (frobenius F ℓ).fieldRange F
      = Module.finrank (frobenius K ℓ).fieldRange K :=
  finrank_fieldRange_frobenius_eq_of_finiteDimensional K F ℓ

end Engine

namespace RatFunc

section AnyField

variable (K : Type*) [Field K]

@[simp]
theorem intDegree_X_pow (n : ℕ) : (RatFunc.X ^ n : RatFunc K).intDegree = n := by
  exact (Stacks.ratFunc_intDegree_pow (RatFunc.X : RatFunc K) n).trans
    (by rw [RatFunc.intDegree_X, mul_one])

theorem X_pow_ne_C {n : ℕ} (hn : n ≠ 0) (c : K) : (RatFunc.X ^ n : RatFunc K) ≠ RatFunc.C c := by
  intro eq
  have impossible : (n : ℤ) = 0 :=
    (intDegree_X_pow K n).symm.trans ((congrArg RatFunc.intDegree eq).trans (intDegree_C c))
  exact (Nat.cast_ne_zero.mpr hn : (n : ℤ) ≠ 0) impossible

theorem finrank_adjoin_X_pow (n : ℕ) :
    Module.finrank (IntermediateField.adjoin K {(RatFunc.X ^ n : RatFunc K)}) (RatFunc K)
      = n := by
  have height := RatFunc.finrank_eq_max_natDegree (RatFunc.X ^ n : RatFunc K)
  simpa only [RatFunc.denom_X_pow, Polynomial.natDegree_one, RatFunc.num_X_pow,
    Polynomial.natDegree_X_pow, Nat.max_eq_left (Nat.zero_le n)] using height

theorem isIntegral_adjoin_X_pow (n : ℕ) (hn : n ≠ 0) :
    IsIntegral (IntermediateField.adjoin K {(RatFunc.X ^ n : RatFunc K)})
      (RatFunc.X : RatFunc K) := by
  have positive : 0 < Module.finrank
      (IntermediateField.adjoin K {(RatFunc.X ^ n : RatFunc K)}) (RatFunc K) := by
    rw [finrank_adjoin_X_pow]
    exact Nat.pos_of_ne_zero hn
  have : FiniteDimensional (IntermediateField.adjoin K {(RatFunc.X ^ n : RatFunc K)})
      (RatFunc K) := FiniteDimensional.of_finrank_pos positive
  exact Algebra.IsIntegral.isIntegral _

/-- The power basis of the rational function field over the field generated by a nonzero power
of its variable. -/
noncomputable def powerBasisAdjoinXPow (n : ℕ) (hn : n ≠ 0) :
    PowerBasis (IntermediateField.adjoin K {(RatFunc.X ^ n : RatFunc K)}) (RatFunc K) :=
  PowerBasis.ofAdjoinSimpleEqTop (isIntegral_adjoin_X_pow K n hn)
    (RatFunc.IntermediateField.adjoin_X _)

@[simp]
theorem powerBasisAdjoinXPow_gen (n : ℕ) (hn : n ≠ 0) :
    (powerBasisAdjoinXPow K n hn).gen = RatFunc.X := by
  exact PowerBasis.ofAdjoinSimpleEqTop_gen (isIntegral_adjoin_X_pow K n hn)
    (RatFunc.IntermediateField.adjoin_X _)

@[simp]
theorem powerBasisAdjoinXPow_dim (n : ℕ) (hn : n ≠ 0) :
    (powerBasisAdjoinXPow K n hn).dim = n := by
  exact (powerBasisAdjoinXPow K n hn).finrank.symm.trans (finrank_adjoin_X_pow K n)

theorem powerBasisAdjoinXPow_basis_apply (n : ℕ) (hn : n ≠ 0)
    (i : Fin (powerBasisAdjoinXPow K n hn).dim) :
    (powerBasisAdjoinXPow K n hn).basis i = (RatFunc.X : RatFunc K) ^ (i : ℕ) := by
  exact ((powerBasisAdjoinXPow K n hn).basis_eq_pow i).trans
    (congrArg (fun x : RatFunc K => x ^ (i : ℕ)) (powerBasisAdjoinXPow_gen K n hn))

end AnyField

section NotAPower

variable (K : Type*) [Field K]

theorem pow_ne_X {n : ℕ} (hn : 2 ≤ n) (g : RatFunc K) : g ^ n ≠ RatFunc.X := by
  intro eq
  have product : (n : ℤ) * g.intDegree = 1 :=
    (Stacks.ratFunc_intDegree_pow g n).symm.trans
      ((congrArg RatFunc.intDegree eq).trans RatFunc.intDegree_X)
  rcases le_or_gt g.intDegree 0 with h | h
  · have bound := mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg n) h
    omega
  · have bound := mul_le_mul_of_nonneg_left (show (1 : ℤ) ≤ g.intDegree by omega)
      (Int.natCast_nonneg n)
    rw [mul_one] at bound
    omega

variable (ℓ : ℕ) [Fact ℓ.Prime] [CharP K ℓ]

theorem X_notMem_fieldRange_frobenius :
    (RatFunc.X : RatFunc K) ∉ (frobenius (RatFunc K) ℓ).fieldRange := by
  exact fun h => (RingHom.mem_fieldRange.mp h).elim fun g hg =>
    pow_ne_X K (Fact.out : ℓ.Prime).two_le g hg

theorem fieldRange_frobenius_ne_top :
    (frobenius (RatFunc K) ℓ).fieldRange ≠ ⊤ := by
  intro full
  obtain ⟨g, eq⟩ := RingHom.fieldRange_eq_top_iff.mp full RatFunc.X
  exact pow_ne_X K (Fact.out : ℓ.Prime).two_le g eq

end NotAPower

section PerfectConstants

variable (K : Type*) [Field K] (ℓ : ℕ) [Fact ℓ.Prime] [CharP K ℓ]

theorem pow_char_aeval_X (r : Polynomial K) :
    (Polynomial.aeval (RatFunc.X : RatFunc K) r) ^ ℓ
      = Polynomial.aeval ((RatFunc.X ^ ℓ : RatFunc K)) (r.map (frobenius K ℓ)) := by
  have natural : (algebraMap K (RatFunc K)).comp (frobenius K ℓ) =
      (frobenius (RatFunc K) ℓ).comp (algebraMap K (RatFunc K)) :=
    RingHom.ext fun c => map_pow (algebraMap K (RatFunc K)) c ℓ
  exact Polynomial.map_aeval_eq_aeval_map natural r RatFunc.X

variable [PerfectRing K ℓ]

/-- The preimage of the field generated by the p-th power contains the variable.
Conversely the range contains the constants by perfectness. -/
theorem fieldRange_frobenius_eq_toSubfield_adjoin :
    (frobenius (RatFunc K) ℓ).fieldRange
      = (IntermediateField.adjoin K {(RatFunc.X ^ ℓ : RatFunc K)}).toSubfield := by
  let φ : RatFunc K →+* RatFunc K := frobenius (RatFunc K) ℓ
  let E := IntermediateField.adjoin K {(RatFunc.X ^ ℓ : RatFunc K)}
  let ι : K →+* RatFunc K := algebraMap K (RatFunc K)
  have commutes (a : K) : φ (ι a) = ι (frobenius K ℓ a) := (map_pow ι a ℓ).symm
  apply le_antisymm
  · have closed (a : K) : ι a ∈ E.toSubfield.comap φ := by
      change φ (ι a) ∈ E
      rw [commutes]
      exact E.algebraMap_mem _
    let pre : IntermediateField K (RatFunc K) :=
      (E.toSubfield.comap φ).toIntermediateField closed
    have contains : (RatFunc.X : RatFunc K) ∈ pre := by
      change (RatFunc.X ^ ℓ : RatFunc K) ∈ E
      exact IntermediateField.mem_adjoin_simple_self K _
    have all : (⊤ : IntermediateField K (RatFunc K)) ≤ pre := by
      rw [← RatFunc.adjoin_X (K := K)]
      exact IntermediateField.adjoin_simple_le_iff.mpr contains
    rintro _ ⟨g, rfl⟩
    exact all (show g ∈ (⊤ : IntermediateField K (RatFunc K)) from IntermediateField.mem_top)
  · have constants (a : K) : ι a ∈ φ.fieldRange := by
      obtain ⟨b, hb⟩ := (frobeniusEquiv K ℓ).surjective a
      exact ⟨ι b, (commutes b).trans (congrArg ι hb)⟩
    let image : IntermediateField K (RatFunc K) := φ.fieldRange.toIntermediateField constants
    have generates : E ≤ image := IntermediateField.adjoin_simple_le_iff.mpr
      (show (RatFunc.X ^ ℓ : RatFunc K) ∈ image from φ.mem_fieldRange_self RatFunc.X)
    exact fun z hz => generates (show z ∈ E from hz)

theorem mem_fieldRange_frobenius_iff (z : RatFunc K) :
    z ∈ (frobenius (RatFunc K) ℓ).fieldRange
      ↔ z ∈ IntermediateField.adjoin K {(RatFunc.X ^ ℓ : RatFunc K)} := by
  rw [fieldRange_frobenius_eq_toSubfield_adjoin]
  exact IntermediateField.mem_toSubfield _ _

theorem finrank_fieldRange_frobenius :
    Module.finrank (frobenius (RatFunc K) ℓ).fieldRange (RatFunc K) = ℓ := by
  rw [fieldRange_frobenius_eq_toSubfield_adjoin]
  exact (IntermediateField.finrank_toSubfield_eq _).trans (finrank_adjoin_X_pow K ℓ)

end PerfectConstants

end RatFunc

section Consumer

variable {K₀ F : Type*} [Field K₀] [Field F] [Algebra K₀ F]
variable {ℓ : ℕ} [Fact ℓ.Prime] [CharP F ℓ]

theorem AlgHom.finrank_fieldRange_of_forall_pow (φ : F →ₐ[K₀] F) (hφ : ∀ x, φ x = x ^ ℓ) :
    Module.finrank φ.fieldRange F = Module.finrank (frobenius F ℓ).fieldRange F := by
  have ranges : φ.fieldRange.toSubfield = (frobenius F ℓ).fieldRange := by
    rw [AlgHom.fieldRange_toSubfield]
    exact congrArg RingHom.fieldRange (show (φ : F →+* F) = frobenius F ℓ from
      RingHom.ext fun x => hφ x)
  exact (IntermediateField.finrank_toSubfield_eq φ.fieldRange).symm.trans
    (congrArg (fun A : Subfield F => Module.finrank A F) ranges)

theorem AlgHom.finrank_fieldRange_eq_char_of_ringEquiv_ratFunc {K : Type*} [Field K]
    [CharP K ℓ] [PerfectRing K ℓ] (e : F ≃+* RatFunc K) (φ : F →ₐ[K₀] F)
    (hφ : ∀ x, φ x = x ^ ℓ) :
    Module.finrank φ.fieldRange F = ℓ := by
  exact (φ.finrank_fieldRange_of_forall_pow hφ).trans
    ((finrank_fieldRange_frobenius_eq_of_ringEquiv ℓ e).trans
      (RatFunc.finrank_fieldRange_frobenius K ℓ))

theorem AlgHom.finrank_fieldRange_eq_char_of_finiteDimensional {K F₀ : Type*} [Field K]
    [Field F₀] [Algebra F₀ F] [FiniteDimensional F₀ F] [CharP K ℓ] [CharP F₀ ℓ]
    [PerfectRing K ℓ] (e : F₀ ≃+* RatFunc K) (φ : F →ₐ[K₀] F) (hφ : ∀ x, φ x = x ^ ℓ) :
    Module.finrank φ.fieldRange F = ℓ := by
  have base : Module.finrank (frobenius F₀ ℓ).fieldRange F₀ = ℓ :=
    (finrank_fieldRange_frobenius_eq_of_ringEquiv ℓ e).trans
      (RatFunc.finrank_fieldRange_frobenius K ℓ)
  exact (φ.finrank_fieldRange_of_forall_pow hφ).trans
    ((finrank_fieldRange_frobenius_eq_of_finiteDimensional F₀ F ℓ).trans base)

end Consumer

section Gates

theorem RatFunc.finrank_fieldRange_frobenius_two :
    Module.finrank (frobenius (RatFunc (ZMod 2)) 2).fieldRange (RatFunc (ZMod 2)) = 2 :=
  RatFunc.finrank_fieldRange_frobenius (ZMod 2) 2

theorem RatFunc.gate_finrank_ne_one :
    Module.finrank (frobenius (RatFunc (ZMod 2)) 2).fieldRange (RatFunc (ZMod 2)) ≠ 1 := by
  exact fun h => (by decide : (2 : ℕ) ≠ 1) (RatFunc.finrank_fieldRange_frobenius_two.symm.trans h)

theorem RatFunc.gate_engine_self :
    Module.finrank (frobenius (RatFunc (ZMod 2)) 2).fieldRange (RatFunc (ZMod 2)) = 2 := by
  apply (finrank_fieldRange_frobenius_eq_of_finiteDimensional (RatFunc (ZMod 2))
    (RatFunc (ZMod 2)) 2).trans
  exact RatFunc.finrank_fieldRange_frobenius_two

end Gates

end

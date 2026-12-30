/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.Module.SpanRank
public import Mathlib.Algebra.Module.SpanRankOperations
public import Mathlib.RingTheory.Ideal.Maps
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.Ideal.Quotient.Noetherian
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.KrullDimension.Regular
public import Mathlib.RingTheory.KrullDimension.Zero
public import Mathlib.RingTheory.LocalRing.RingHom.Basic
public import Mathlib.RingTheory.Ideal.Cotangent
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.RingTheory.DualNumber
public import Mathlib.Algebra.DualNumber
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Finset.Card
public import Mathlib.Algebra.Field.Rat
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import Mathlib.RingTheory.Noetherian.Basic
public import Mathlib.RingTheory.PrincipalIdealDomain
public import Mathlib.Tactic.Set
public import StacksFrontier.RingTheory.RegularLocalRing.Criteria

import StacksFrontier.RingTheory.RegularLocalRing.Basic

/-! # Generators under a surjection and regularity across a principal kernel

Combining two finite generating sets gives a bound even when the source
is not Noetherian. The cotangent bound uses the Stacks local criterion.
The two examples distinguish a parameter from a square-zero kernel.
-/

@[expose] public section

noncomputable section

open IsLocalRing

namespace RegularLocalRingQuotientAscent

section GeneratorCounting

variable {A B : Type*} [CommRing A] [CommRing B]

theorem spanFinrank_comap_le_of_surjective {f : A →+* B} (hf : Function.Surjective f)
    {J : Ideal B} (hJ : Submodule.FG J) (hker : Submodule.FG (RingHom.ker f)) :
    (J.comap f).spanFinrank ≤ J.spanFinrank + (RingHom.ker f).spanFinrank := by
  classical
  obtain ⟨u, sizeU, genU⟩ := hJ.exists_span_finset_card_eq_spanFinrank
  obtain ⟨v, sizeV, genV⟩ := hker.exists_span_finset_card_eq_spanFinrank
  rw [Ideal.submodule_span_eq] at genU genV
  let lift := Function.surjInv hf
  let w := u.image lift
  have image : Ideal.map f (Ideal.span (w : Set A)) = J := by
    have comp : (fun x => f (lift x)) = id := funext (Function.surjInv_eq hf)
    rw [Ideal.map_span, show w = u.image lift from rfl, Finset.coe_image,
      Set.image_image, comp, Set.image_id, genU]
  have gen : Ideal.span (↑(w ∪ v) : Set A) = J.comap f := by
    rw [Finset.coe_union, Ideal.span_union, genV, ← image, Ideal.comap_map_of_surjective' f hf]
  rw [← gen, ← Ideal.submodule_span_eq, ← sizeU, ← sizeV]
  refine (Submodule.spanFinrank_span_le_ncard_of_finite (w ∪ v).finite_toSet).trans ?_
  rw [Set.ncard_coe_finset]
  exact (Finset.card_union_le w v).trans (Nat.add_le_add Finset.card_image_le le_rfl)

theorem spanFinrank_maximalIdeal_le_of_surjective [IsLocalRing A] [IsLocalRing B]
    [IsNoetherianRing B] (f : A →+* B) (hf : Function.Surjective f)
    (hker : Submodule.FG (RingHom.ker f)) :
    (maximalIdeal A).spanFinrank ≤ (maximalIdeal B).spanFinrank + (RingHom.ker f).spanFinrank := by
  have : IsLocalHom f := IsLocalHom.of_surjective f hf
  simpa only [maximalIdeal_comap f] using
    spanFinrank_comap_le_of_surjective hf (IsNoetherian.noetherian (maximalIdeal B)) hker

theorem finrank_cotangentSpace_le_of_surjective [IsLocalRing A] [IsLocalRing B]
    [IsNoetherianRing A] [IsNoetherianRing B] (f : A →+* B) (hf : Function.Surjective f) :
    Module.finrank (ResidueField A) (CotangentSpace A)
      ≤ Module.finrank (ResidueField B) (CotangentSpace B) + (RingHom.ker f).spanFinrank := by
  simpa only [spanFinrank_maximalIdeal_eq_finrank_cotangentSpace, Nat.add_comm] using
    key_generator_bound A B f hf

end GeneratorCounting

section Ascent

variable {A : Type*} [CommRing A] [IsLocalRing A] [IsNoetherianRing A]

theorem isRegularLocalRing_of_surjective_ker_span_singleton {B : Type*} [CommRing B]
    (f : A →+* B) (hf : Function.Surjective f) {x : A}
    (hker : RingHom.ker f = Ideal.span {x}) (_hx : x ∈ maximalIdeal A)
    (hnzd : x ∈ nonZeroDivisors A) (hB : IsRegularLocalRing B) :
    IsRegularLocalRing A := by
  apply isRegularLocalRing_of_nonZeroDivisor A x hnzd
  rw [← hker]
  exact IsRegularLocalRing.of_ringEquiv (RingHom.quotientKerEquivOfSurjective hf).symm

end Ascent

section Gates

variable (p : ℕ) [Fact p.Prime]

/-- The residue ring of the p-adic integers is the field of integers modulo p. -/
def padicIntQuotientSpanPEquiv : (ℤ_[p] ⧸ Ideal.span {(p : ℤ_[p])}) ≃+* ZMod p :=
  (Ideal.quotEquivOfEq
    (PadicInt.ker_toZMod.trans PadicInt.maximalIdeal_eq_span_p).symm).trans
    (RingHom.quotientKerEquivOfSurjective (ZMod.ringHom_surjective PadicInt.toZMod))

theorem gate_padicInt_hypotheses :
    (p : ℤ_[p]) ∈ maximalIdeal ℤ_[p] ∧ (p : ℤ_[p]) ∈ nonZeroDivisors ℤ_[p] ∧
      IsRegularLocalRing (ℤ_[p] ⧸ Ideal.span {(p : ℤ_[p])}) := by
  have nz : (p : ℤ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out (p := p.Prime)).ne_zero
  exact ⟨by rw [PadicInt.maximalIdeal_eq_span_p]; exact Ideal.mem_span_singleton_self _,
    mem_nonZeroDivisors_of_ne_zero nz,
    IsRegularLocalRing.of_ringEquiv (padicIntQuotientSpanPEquiv p).symm⟩

theorem gate_isRegularLocalRing_padicInt : IsRegularLocalRing ℤ_[p] := by
  have : IsNoetherianRing ℤ_[p] := PrincipalIdealRing.isNoetherianRing
  exact isRegularLocalRing_of_surjective_ker_span_singleton (x := (p : ℤ_[p])) PadicInt.toZMod
    (ZMod.ringHom_surjective PadicInt.toZMod)
    (by rw [PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p])
    (gate_padicInt_hypotheses p).1 (gate_padicInt_hypotheses p).2.1 inferInstance

theorem gate_padicInt_conclusion_consistency : IsRegularLocalRing ℤ_[p] := by
  have : IsNoetherianRing ℤ_[p] := PrincipalIdealRing.isNoetherianRing
  infer_instance

theorem gate_padicInt_dimension_jump :
    ringKrullDim (ℤ_[p] ⧸ Ideal.span {(p : ℤ_[p])}) + 1 = ringKrullDim ℤ_[p] := by
  rw [(padicIntQuotientSpanPEquiv p).ringKrullDim, ringKrullDim_eq_zero_of_field,
    zero_add, IsDiscreteValuationRing.ringKrullDim_eq_one]

end Gates

section Teeth

/-- The ring homomorphism sending a dual number to its constant coefficient. -/
def dualNumberFst (K : Type*) [CommRing K] : DualNumber K →+* K :=
  (TrivSqZeroExt.fstHom K K K).toRingHom

@[simp] theorem dualNumberFst_apply (K : Type*) [CommRing K] (x : DualNumber K) :
    dualNumberFst K x = TrivSqZeroExt.fst x := rfl

theorem ker_dualNumberFst (K : Type*) [CommRing K] :
    RingHom.ker (dualNumberFst K) = Ideal.span {(DualNumber.eps : DualNumber K)} := by
  refine Ideal.ext fun x => ?_
  rw [RingHom.mem_ker, dualNumberFst_apply]
  exact DualNumber.fst_eq_zero_iff_eps_dvd.trans Ideal.mem_span_singleton.symm

theorem dualNumberFst_surjective (K : Type*) [CommRing K] :
    Function.Surjective (dualNumberFst K) :=
  TrivSqZeroExt.fst_surjective

/-- Quotienting the dual numbers by the infinitesimal generator recovers the base ring. -/
def dualNumberQuotientSpanEpsEquiv (K : Type*) [CommRing K] :
    (DualNumber K ⧸ Ideal.span {(DualNumber.eps : DualNumber K)}) ≃+* K :=
  (Ideal.quotEquivOfEq (ker_dualNumberFst K).symm).trans
    (RingHom.quotientKerEquivOfSurjective (dualNumberFst_surjective K))

theorem quotient_span_eps_isRegularLocalRing :
    IsRegularLocalRing (DualNumber ℚ ⧸ Ideal.span {(DualNumber.eps : DualNumber ℚ)}) :=
  IsRegularLocalRing.of_ringEquiv (dualNumberQuotientSpanEpsEquiv ℚ).symm

theorem eps_ne_zero : (DualNumber.eps : DualNumber ℚ) ≠ 0 := by
  exact fun eq => one_ne_zero (show (1 : ℚ) = 0 from congrArg TrivSqZeroExt.snd eq)

theorem eps_notMem_nonZeroDivisors :
    (DualNumber.eps : DualNumber ℚ) ∉ nonZeroDivisors (DualNumber ℚ) :=
  fun regular => eps_ne_zero
    ((mem_nonZeroDivisors_iff.mp regular).1 _ DualNumber.eps_mul_eps)

theorem eps_mem_maximalIdeal :
    (DualNumber.eps : DualNumber ℚ) ∈ maximalIdeal (DualNumber ℚ) := by
  rw [DualNumber.maximalIdeal_eq_span_singleton_eps, Ideal.mem_span_singleton]

theorem not_isRegularLocalRing_dualNumber : ¬ IsRegularLocalRing (DualNumber ℚ) := by
  intro reg
  have : IsDomain (DualNumber ℚ) := IsRegularLocalRing.isDomain _
  exact eps_notMem_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero eps_ne_zero)

theorem not_forall_isRegularLocalRing_of_quotient_dropping_nonZeroDivisor :
    ¬ (∀ (A : Type) [CommRing A] [IsLocalRing A] [IsNoetherianRing A] (x : A),
        x ∈ maximalIdeal A → IsRegularLocalRing (A ⧸ Ideal.span {x}) →
        IsRegularLocalRing A) := by
  intro hclaim
  have : IsNoetherianRing (DualNumber ℚ) := PrincipalIdealRing.isNoetherianRing
  exact not_isRegularLocalRing_dualNumber
    (hclaim (DualNumber ℚ) DualNumber.eps eps_mem_maximalIdeal
      quotient_span_eps_isRegularLocalRing)

end Teeth

end RegularLocalRingQuotientAscent

end

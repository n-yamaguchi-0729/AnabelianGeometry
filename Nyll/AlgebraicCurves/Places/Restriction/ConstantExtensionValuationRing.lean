/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Places.ValuationRings.BasicValuationSubringFiniteDimensional
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

import Mathlib.RingTheory.KrullDimension.PID
import Mathlib.RingTheory.PowerBasis
import Nyll.SchemeTheory.RingTheory.LinearAlgebra.DisjointSpanCoefficients
import Nyll.ValuedFieldTheory.Valuation.Subring.Nonunits
import Nyll.ValuedFieldTheory.Valuation.ComapResidueCharacteristic

/-!
# Valuation rings after extending constants

The generated algebra is the span of the image of the original valuation
ring. Reduction modulo a parameter gives polynomial representatives. Powers
of the parameter can then be detected in fractions by comparing valuations.
-/

@[expose] public section

noncomputable section

open Polynomial IsLocalRing

namespace AlgebraicCurve.Place.ConstantExtensionValuationRing

section ValSub

variable {L : Type*} [Field L]

theorem mul_mem_nonunits (B : ValuationSubring L) {b x : L} (hb : b ∈ B)
    (hx : x ∈ B.nonunits) : b * x ∈ B.nonunits := by
  rw [mul_comm]
  exact B.mul_mem_nonunits hx hb

theorem valuation_eq_one_of_notMem_nonunits (B : ValuationSubring L) {x : L} (hxB : x ∈ B)
    (hx : x ∉ B.nonunits) : B.valuation x = 1 := by
  exact ((B.valuation_le_one_iff x).mpr hxB).antisymm
    (le_of_not_gt fun less => hx (B.mem_nonunits_iff.mpr less))

theorem ne_zero_of_notMem_nonunits (B : ValuationSubring L) {x : L} (hx : x ∉ B.nonunits) :
    x ≠ 0 := by
  exact fun e => hx (e.symm ▸ B.nonunits.zero_mem)

theorem isUnit_mk_of_notMem_nonunits (B : ValuationSubring L) {x : L} (hxB : x ∈ B)
    (hx : x ∉ B.nonunits) : IsUnit (⟨x, hxB⟩ : B) := by
  refine isUnit_iff_exists_inv.mpr ⟨⟨x⁻¹, B.inv_mem_of_not_mem_nonunits hx⟩, ?_⟩
  exact Subtype.ext (mul_inv_cancel₀ (ne_zero_of_notMem_nonunits B hx))

theorem mul_notMem_nonunits (B : ValuationSubring L) {x y : L} (hxB : x ∈ B) (hyB : y ∈ B)
    (hx : x ∉ B.nonunits) (hy : y ∉ B.nonunits) : x * y ∉ B.nonunits := by
  have unit := (isUnit_mk_of_notMem_nonunits B hxB hx).mul (isUnit_mk_of_notMem_nonunits B hyB hy)
  intro bad
  exact (IsLocalRing.mem_maximalIdeal _).mp
    ((B.coe_mem_nonunits_iff (a := (⟨x, hxB⟩ : B) * ⟨y, hyB⟩)).mp bad) unit

end ValSub

section Over

variable {k K F₀ F : Type*} [Field k] [Field K] [Field F₀] [Field F]
  [Algebra k F₀] [Algebra K F] [Algebra F₀ F]

/-- The upper place lies above the given place. -/
def Over (v : Place k F₀) (W : Place K F) : Prop :=
  W.toValuationSubring.comap (algebraMap F₀ F) = v.toValuationSubring

theorem mem_iff_of_over {v : Place k F₀} {W : Place K F} (hW : Over v W) (f : F₀) :
    f ∈ v.toValuationSubring ↔ algebraMap F₀ F f ∈ W.toValuationSubring := by
  exact SetLike.ext_iff.mp (Eq.symm hW) f

theorem nonunits_iff_of_over {v : Place k F₀} {W : Place K F} (hW : Over v W) (f : F₀) :
    algebraMap F₀ F f ∈ W.toValuationSubring.nonunits ↔ f ∈ v.toValuationSubring.nonunits := by
  unfold Over at hW
  rw [← W.toValuationSubring.mem_nonunits_comap_iff, hW]

end Over

section ResidueData

variable {k F₀ : Type*} [Field k] [Field F₀] [Algebra k F₀]

/-- Reduction with its action on the constants. -/
def residueₐ (v : Place k F₀) : v.toValuationSubring →ₐ[k] v.ResidueField :=
  IsScalarTower.toAlgHom k v.toValuationSubring v.ResidueField

@[scoped simp] theorem residueₐ_apply (v : Place k F₀) (x : v.toValuationSubring) :
    residueₐ v x = IsLocalRing.residue _ x := rfl

theorem residue_aeval (v : Place k F₀) (θ : v.toValuationSubring) (P : k[X]) :
    IsLocalRing.residue _ (aeval θ P) = aeval (IsLocalRing.residue _ θ) P := by
  exact (aeval_algHom_apply (residueₐ v) θ P).symm

theorem exists_poly_add_mul (v : Place k F₀) [Module.Finite k v.ResidueField]
    {θ π : v.toValuationSubring} (hπ : Irreducible π)
    (hθ : IntermediateField.adjoin k {IsLocalRing.residue _ θ} = ⊤) (f : v.toValuationSubring) :
    ∃ P : k[X], ∃ g : v.toValuationSubring, f = aeval θ P + π * g := by
  have surj : Function.Surjective (aeval (R := k) (IsLocalRing.residue _ θ)) := by
    intro a
    apply (AlgHom.mem_range _).mp
    rw [← Algebra.adjoin_singleton_eq_range_aeval,
      ← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
        (IsIntegral.of_finite k (IsLocalRing.residue _ θ)).isAlgebraic, hθ]
    exact IntermediateField.mem_top
  obtain ⟨P, hp⟩ := surj (IsLocalRing.residue _ f)
  have divides : π ∣ f - aeval θ P := by
    rw [← Ideal.mem_span_singleton, ← hπ.maximalIdeal_eq, ← IsLocalRing.residue_eq_zero_iff,
      map_sub, residue_aeval, hp, sub_self]
  obtain ⟨g, hg⟩ := divides
  exact ⟨P, g, (sub_eq_iff_eq_add'.mp hg)⟩

theorem aeval_minpoly_mem (v : Place k F₀) (θ : v.toValuationSubring) :
    aeval θ (minpoly k (IsLocalRing.residue _ θ)) ∈ maximalIdeal v.toValuationSubring := by
  apply (IsLocalRing.residue_eq_zero_iff _).mp
  exact (residue_aeval v θ _).trans (minpoly.aeval k _)

theorem exists_aeval_minpoly_eq (v : Place k F₀) {θ π : v.toValuationSubring}
    (hπ : Irreducible π) :
    ∃ g : v.toValuationSubring, aeval θ (minpoly k (IsLocalRing.residue _ θ)) = π * g := by
  apply Ideal.mem_span_singleton.mp
  rw [← hπ.maximalIdeal_eq]
  exact aeval_minpoly_mem v θ

theorem natDegree_minpoly_eq_deg (v : Place k F₀) [Module.Finite k v.ResidueField]
    {θ : v.toValuationSubring}
    (hθ : IntermediateField.adjoin k {IsLocalRing.residue _ θ} = ⊤) :
    (minpoly k (IsLocalRing.residue _ θ)).natDegree = v.deg := by
  have d := IntermediateField.adjoin.finrank (IsIntegral.of_finite k (IsLocalRing.residue _ θ))
  rw [hθ, IntermediateField.finrank_top'] at d
  exact d.symm

theorem coe_aeval (v : Place k F₀) (θ : v.toValuationSubring) (P : k[X]) :
    ((aeval θ P : v.toValuationSubring) : F₀) = aeval (θ : F₀) P := by
  exact (aeval_algHom_apply (IsScalarTower.toAlgHom k v.toValuationSubring F₀) θ P).symm

theorem coeff_eq_zero_of_sum_smul_pow_mem (v : Place k F₀) (θ : v.toValuationSubring)
    (a : Fin (minpoly k (IsLocalRing.residue _ θ)).natDegree → k)
    (h : v.toValuationSubring.valuation (∑ i, a i • (θ : F₀) ^ (i : ℕ)) < 1) :
    ∀ i, a i = 0 := by
  let lift := IsScalarTower.toAlgHom k v.toValuationSubring F₀
  let z := ∑ i, a i • θ ^ (i : ℕ)
  have small : lift z ∈ v.toValuationSubring.nonunits := by
    apply v.toValuationSubring.mem_nonunits_iff.mpr
    unfold z
    simp only [map_sum, map_smul, map_pow]
    exact h
  have atZero : residueₐ v z = 0 := (IsLocalRing.residue_eq_zero_iff _).mpr
    ((v.toValuationSubring.coe_mem_nonunits_iff (a := z)).mp small)
  apply Fintype.linearIndependent_iff.mp (linearIndependent_pow (IsLocalRing.residue _ θ)) a
  simpa only [z, map_sum, map_smul, map_pow, residueₐ_apply] using atZero

end ResidueData

section RingR

variable {k K F₀ F : Type*} [Field k] [Field K] [Field F₀] [Field F]
  [Algebra k F₀] [Algebra K F] [Algebra F₀ F] [Algebra k K] [Algebra k F]
  [IsScalarTower k K F] [IsScalarTower k F₀ F]

local notation "ι" => algebraMap F₀ F

variable (K F) in
/-- Adjoin the image of the old valuation ring to the new constants. -/
def Rv (v : Place k F₀) : Subalgebra K F :=
  Algebra.adjoin K ((v.toValuationSubring.toSubring.map ι : Subring F) : Set F)

omit [Algebra k K] [Algebra k F] [IsScalarTower k K F] [IsScalarTower k F₀ F] in
theorem algebraMap_mem_Rv (v : Place k F₀) {f : F₀} (hf : f ∈ v.toValuationSubring) :
    ι f ∈ Rv K F v := by
  exact Algebra.subset_adjoin ⟨_, hf, rfl⟩

omit [Algebra k K] [Algebra k F] [IsScalarTower k K F] [IsScalarTower k F₀ F] in
theorem coe_mem_Rv (v : Place k F₀) (f : v.toValuationSubring) : ι (f : F₀) ∈ Rv K F v := by
  exact algebraMap_mem_Rv v f.property

omit [Algebra k K] [Algebra k F] [IsScalarTower k K F] [IsScalarTower k F₀ F] in
theorem aeval_mem_Rv (v : Place k F₀) {x : F} (hx : x ∈ Rv K F v) (P : K[X]) :
    aeval x P ∈ Rv K F v := by
  let t : Rv K F v := ⟨x, hx⟩
  rw [show x = algebraMap (Rv K F v) F t from rfl, aeval_algebraMap_apply]
  exact (aeval t P).property

omit [Algebra k K] [Algebra k F] [IsScalarTower k K F] [IsScalarTower k F₀ F] in
theorem Rv_le_of_over {v : Place k F₀} {W : Place K F} (hW : Over v W) {x : F}
    (hx : x ∈ Rv K F v) : x ∈ W.toValuationSubring := by
  let A : Subalgebra K F :=
    { W.toValuationSubring.toSubring.toSubsemiring with algebraMap_mem' := W.algebraMap_mem' }
  have inclusion : Rv K F v ≤ A := by
    apply Algebra.adjoin_le
    rintro _ ⟨y, hy, rfl⟩
    exact (mem_iff_of_over hW y).mp hy
  exact inclusion hx

theorem algebraMap_coe_aeval (v : Place k F₀) (θ : v.toValuationSubring) (P : k[X]) :
    ι ((aeval θ P : v.toValuationSubring) : F₀) = aeval (ι (θ : F₀)) (P.map (algebraMap k K)) := by
  rw [coe_aeval, aeval_map_algebraMap]
  exact (aeval_algHom_apply (IsScalarTower.toAlgHom k F₀ F) (θ : F₀) P).symm

omit [Algebra k K] [Algebra k F] [IsScalarTower k K F] [IsScalarTower k F₀ F] in
private theorem span_image (v : Place k F₀) :
    (Rv K F v).toSubmodule = Submodule.span K (ι '' (v.toValuationSubring : Set F₀)) := by
  let B := v.toValuationSubring.toSubring.map ι
  rw [Rv, Algebra.adjoin_eq_span]
  change Submodule.span K (Submonoid.closure (B.toSubmonoid : Set F) : Set F) =
    Submodule.span K (B.toSubmonoid : Set F)
  rw [Submonoid.closure_eq]

theorem exists_decomp (v : Place k F₀) [Module.Finite k v.ResidueField]
    {θ π : v.toValuationSubring} (hπ : Irreducible π)
    (hθ : IntermediateField.adjoin k {IsLocalRing.residue _ θ} = ⊤) {r : F} (hr : r ∈ Rv K F v) :
    ∃ P : K[X], ∃ r' ∈ Rv K F v, r = aeval (ι (θ : F₀)) P + ι (π : F₀) * r' := by
  have span : r ∈ Submodule.span K (ι '' (v.toValuationSubring : Set F₀)) := by
    rw [← span_image]
    exact hr
  clear hr
  induction span using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨a, ha, rfl⟩ := hz
    obtain ⟨P, g, eq⟩ := exists_poly_add_mul v hπ hθ ⟨a, ha⟩
    refine ⟨P.map (algebraMap k K), _, coe_mem_Rv v g, ?_⟩
    rw [← algebraMap_coe_aeval, ← map_mul, ← map_add]
    exact congrArg (fun b : v.toValuationSubring => ι (b : F₀)) eq
  | zero => exact ⟨0, 0, zero_mem _, by rw [map_zero, mul_zero, add_zero]⟩
  | add a b _ _ ha hb =>
    obtain ⟨p, u, hu, rfl⟩ := ha
    obtain ⟨q, w, hw, rfl⟩ := hb
    exact ⟨p + q, u + w, add_mem hu hw, by rw [map_add, mul_add, add_add_add_comm]⟩
  | smul a z _ hz =>
    obtain ⟨p, u, hu, rfl⟩ := hz
    refine ⟨C a * p, a • u, (Rv K F v).toSubmodule.smul_mem a hu, ?_⟩
    rw [smul_add, map_mul, aeval_C, mul_smul_comm, Algebra.smul_def]

omit [Algebra k K] [Algebra k F] [IsScalarTower k K F] [IsScalarTower k F₀ F] in
theorem exists_div (v : Place k F₀)
    (hgen : IntermediateField.adjoin K (Set.range (algebraMap F₀ F)) = ⊤) (x : F) :
    ∃ r ∈ Rv K F v, ∃ s ∈ Rv K F v, s ≠ 0 ∧ x = r / s := by
  let S := ι '' (v.toValuationSubring : Set F₀)
  have top : IntermediateField.adjoin K S = ⊤ := by
    apply top_unique
    rw [← hgen, IntermediateField.adjoin_le_iff]
    rintro _ ⟨a, rfl⟩
    rcases v.toValuationSubring.mem_or_inv_mem a with h | h
    · exact IntermediateField.subset_adjoin K S ⟨a, h, rfl⟩
    · have mem := IntermediateField.subset_adjoin K S (show ι a⁻¹ ∈ S from ⟨_, h, rfl⟩)
      simpa only [map_inv₀, inv_inv] using! inv_mem mem
  rcases eq_or_ne x 0 with rfl | nz
  · exact ⟨0, zero_mem _, 1, one_mem _, one_ne_zero, (zero_div _).symm⟩
  obtain ⟨a, ha, b, hb, eq⟩ := IntermediateField.mem_adjoin_iff_div.mp
    (show x ∈ IntermediateField.adjoin K S by rw [top]; exact IntermediateField.mem_top)
  exact ⟨a, ha, b, hb, fun z => nz (eq.trans (by rw [z, div_zero])), eq⟩

omit [Algebra k K] [Algebra k F] [IsScalarTower k K F] [IsScalarTower k F₀ F] in
theorem exists_sum_of_mem_Rv (v : Place k F₀) {r : F} (hr : r ∈ Rv K F v) :
    ∃ n : ℕ, ∃ c : Fin n → K, ∃ f : Fin n → F₀,
      (∀ i, f i ∈ v.toValuationSubring) ∧ r = ∑ i, c i • ι (f i) := by
  have span : r ∈ Submodule.span K (ι '' (v.toValuationSubring : Set F₀)) := by
    rw [← span_image]
    exact hr
  obtain ⟨n, c, g, h⟩ := Submodule.mem_span_set'.mp span
  have witnesses : ∀ i, ∃ x ∈ v.toValuationSubring, ι x = (g i : F) := fun i => (g i).property
  choose f integral lift using witnesses
  refine ⟨n, c, f, integral, h.symm.trans ?_⟩
  exact Finset.sum_congr rfl fun i _ => congrArg (fun y => c i • y) (lift i).symm

end RingR

theorem one_notMem_nonunits {L : Type*} [Field L] (B : ValuationSubring L) :
    (1 : L) ∉ B.nonunits := by
  exact fun h => ne_of_lt (B.mem_nonunits_iff.mp h) (map_one B.valuation)

section PlaceOrders

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

theorem ord_pos_of_mem_nonunits (W : Place K F) {x : F} (hx : x ∈ W.toValuationSubring.nonunits)
    (hx0 : x ≠ 0) : 0 < W.ord x := by
  have van : W.VanishesAt x := ValuationSubring.mem_nonunits_iff_exists_mem_maximalIdeal.mp hx
  exact (W.vanishesAt_iff.mp van).resolve_left hx0

theorem ord_eq_zero_of_notMem_nonunits (W : Place K F) {x : F} (hxW : x ∈ W.toValuationSubring)
    (hx : x ∉ W.toValuationSubring.nonunits) : W.ord x = 0 := by
  exact W.ord_eq_zero_of_mem_of_inv_mem hxW (W.toValuationSubring.inv_mem_of_not_mem_nonunits hx)

end PlaceOrders

section Factorization

variable {k K F₀ F : Type*} [Field k] [Field K] [Field F₀] [Field F]
  [Algebra k F₀] [Algebra K F] [Algebra F₀ F] [Algebra k K] [Algebra k F]
  [IsScalarTower k K F] [IsScalarTower k F₀ F]

omit [Algebra k K] [Algebra k F] [IsScalarTower k K F] [IsScalarTower k F₀ F] in
/-- Iterating a fixed multiplier reduces positive orders until a unit remains. -/
theorem exists_factor_of_nonunits_mul_eq {v : Place k F₀} {W : Place K F}
    (hW : Over v W) {p e : F} (hPiu : p ∈ W.toValuationSubring.nonunits) (hPi0 : p ≠ 0)
    (heR : e ∈ Rv K F v) (heu : e ∉ W.toValuationSubring.nonunits)
    (hstep : ∀ {r : F}, r ∈ Rv K F v → r ∈ W.toValuationSubring.nonunits →
      ∃ r₂ ∈ Rv K F v, e * r = p * r₂)
    {r : F} (hr : r ∈ Rv K F v) (hr0 : r ≠ 0) :
    ∃ n : ℕ, ∃ s ∈ Rv K F v, ∃ u ∈ Rv K F v, s ∉ W.toValuationSubring.nonunits ∧
      u ∉ W.toValuationSubring.nonunits ∧ s * r = p ^ n * u := by
  have order := ord_eq_zero_of_notMem_nonunits W (Rv_le_of_over hW heR) heu
  have pos := ord_pos_of_mem_nonunits W hPiu hPi0
  have ne := ne_zero_of_notMem_nonunits _ heu
  suffices powers : ∀ m : ℕ, ∀ x ∈ Rv K F v, x ≠ 0 → W.ord x ≤ m →
      ∃ n : ℕ, ∃ u ∈ Rv K F v, u ∉ W.toValuationSubring.nonunits ∧ e ^ n * x = p ^ n * u by
    obtain ⟨n, u, hu, unit, eq⟩ := powers _ r hr hr0 (Int.self_le_toNat _)
    refine ⟨n, e ^ n, pow_mem heR _, u, hu, ?_, unit, eq⟩
    rw [ValuationSubring.mem_nonunits_iff, map_pow,
      valuation_eq_one_of_notMem_nonunits _ (Rv_le_of_over hW heR) heu, one_pow]
    exact lt_irrefl _
  intro m
  induction m with
  | zero =>
    intro x hx nx bound
    refine ⟨0, x, hx, ?_, by rw [pow_zero, pow_zero]⟩
    intro small
    have positive := ord_pos_of_mem_nonunits W small nx
    omega
  | succ m ih =>
    intro x hx nx bound
    by_cases small : x ∈ W.toValuationSubring.nonunits
    · obtain ⟨z, hz, step⟩ := hstep hx small
      have nz := right_ne_zero_of_mul (step ▸ mul_ne_zero ne nx : p * z ≠ 0)
      have compare := congrArg W.ord step
      rw [W.ord_mul ne nx, W.ord_mul hPi0 nz, order, zero_add] at compare
      obtain ⟨n, u, hu, unit, fac⟩ := ih z hz nz (by omega)
      refine ⟨n + 1, u, hu, unit, ?_⟩
      rw [pow_succ e, mul_assoc, step, mul_left_comm, fac, pow_succ' p, mul_assoc]
    · exact ⟨0, x, hx, small, by rw [pow_zero, pow_zero]⟩

end Factorization

private theorem factor_value {L : Type*} [Field L] (B : ValuationSubring L)
    {p x s u : L} {n : ℕ} (hs : s ∈ B) (hu : u ∈ B)
    (ns : s ∉ B.nonunits) (nu : u ∉ B.nonunits) (eq : s * x = p ^ n * u) :
    B.valuation x = B.valuation p ^ n := by
  calc
    _ = B.valuation (s * x) := by rw [map_mul, valuation_eq_one_of_notMem_nonunits B hs ns, one_mul]
    _ = _ := by rw [eq, map_mul, map_pow, valuation_eq_one_of_notMem_nonunits B hu nu, mul_one]

theorem div_mem_iff_of_factor {L : Type*} [Field L] (B : ValuationSubring L)
    {ϖ r s sr ur ss us : L} (hϖ : ϖ ∈ B.nonunits) (hϖ0 : ϖ ≠ 0)
    (hsrB : sr ∈ B) (hurB : ur ∈ B) (hssB : ss ∈ B) (husB : us ∈ B)
    (hsr : sr ∉ B.nonunits) (hur : ur ∉ B.nonunits) (hss : ss ∉ B.nonunits)
    (hus : us ∉ B.nonunits) (hs0 : s ≠ 0) {a b : ℕ}
    (hfr : sr * r = ϖ ^ a * ur) (hfs : ss * s = ϖ ^ b * us) :
    r / s ∈ B ↔ b ≤ a := by
  have pos : 0 < B.valuation ϖ := pos_iff_ne_zero.mpr ((Valuation.ne_zero_iff _).mpr hϖ0)
  have den : 0 < B.valuation s := pos_iff_ne_zero.mpr ((Valuation.ne_zero_iff _).mpr hs0)
  rw [← B.valuation_le_one_iff, map_div₀, div_le_one₀ den,
    factor_value B hsrB hurB hsr hur hfr, factor_value B hssB husB hss hus hfs]
  exact pow_le_pow_iff_right_of_lt_one₀ pos (B.mem_nonunits_iff.mp hϖ)

theorem div_mem_nonunits_iff_of_factor {L : Type*} [Field L] (B : ValuationSubring L)
    {ϖ r s sr ur ss us : L} (hϖ : ϖ ∈ B.nonunits) (hϖ0 : ϖ ≠ 0)
    (hsrB : sr ∈ B) (hurB : ur ∈ B) (hssB : ss ∈ B) (husB : us ∈ B)
    (hsr : sr ∉ B.nonunits) (hur : ur ∉ B.nonunits) (hss : ss ∉ B.nonunits)
    (hus : us ∉ B.nonunits) (hs0 : s ≠ 0) {a b : ℕ}
    (hfr : sr * r = ϖ ^ a * ur) (hfs : ss * s = ϖ ^ b * us) :
    r / s ∈ B.nonunits ↔ b < a := by
  have nz : r ≠ 0 := by
    have product : sr * r ≠ 0 := by
      rw [hfr]
      exact mul_ne_zero (pow_ne_zero _ hϖ0) (ne_zero_of_notMem_nonunits _ hur)
    exact right_ne_zero_of_mul product
  rw [B.mem_nonunits_iff_or, inv_div]
  exact (or_iff_right (div_ne_zero nz hs0)).trans
    ((not_congr (div_mem_iff_of_factor B hϖ hϖ0 hssB husB hsrB hurB hss hus hsr hur nz
      hfs hfr)).trans not_le)

section ResiduePowers

variable {k K F₀ F : Type*} [Field k] [Field K] [Field F₀] [Field F]
  [Algebra k F₀] [Algebra K F] [Algebra F₀ F] [Algebra k K] [Algebra k F]
  [IsScalarTower k K F] [IsScalarTower k F₀ F]

local notation "ι" => algebraMap F₀ F

/-- The maximal ideal viewed as a vector subspace of the original field. -/
def nonunitsSubmodule (v : Place k F₀) : Submodule k F₀ :=
  { v.toValuationSubring.nonunits.toAddSubgroup.toAddSubmonoid with
    smul_mem' := by
      intro a x hx
      rw [Algebra.smul_def, mul_comm]
      exact v.toValuationSubring.mul_mem_nonunits hx (v.algebraMap_mem' a) }

theorem linearIndependent_pow_theta (v : Place k F₀) (θ : v.toValuationSubring) :
    LinearIndependent k
      (fun i : Fin (minpoly k (IsLocalRing.residue _ θ)).natDegree => (θ : F₀) ^ (i : ℕ)) := by
  apply Fintype.linearIndependent_iff.mpr
  intro c eq
  exact coeff_eq_zero_of_sum_smul_pow_mem v θ c (by rw [eq, map_zero]; exact zero_lt_one)

theorem disjoint_span_pow_nonunits (v : Place k F₀) (θ : v.toValuationSubring) :
    Disjoint (Submodule.span k (Set.range
      (fun i : Fin (minpoly k (IsLocalRing.residue _ θ)).natDegree => (θ : F₀) ^ (i : ℕ))))
      (nonunitsSubmodule v) := by
  apply Submodule.disjoint_def.mpr
  intro x hx zero
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun k).mp hx
  have vanish : c = 0 := funext (coeff_eq_zero_of_sum_smul_pow_mem v θ c zero)
  rw [vanish]
  exact Finset.sum_eq_zero fun _ _ => zero_smul _ _

theorem coeff_eq_zero_of_LD
    (hLD : ∀ (n : ℕ) (f : Fin n → F₀) (c : Fin n → K), LinearIndependent k f →
      ∑ i, algebraMap K F (c i) * algebraMap F₀ F (f i) = 0 → ∀ i, c i = 0)
    (v : Place k F₀) (θ : v.toValuationSubring)
    (a : Fin (minpoly k (IsLocalRing.residue _ θ)).natDegree → K) {y : F}
    (hy : y ∈ Submodule.span K (algebraMap F₀ F '' (nonunitsSubmodule v : Set F₀)))
    (h : ∑ i, a i • ι (θ : F₀) ^ (i : ℕ) = y) : ∀ i, a i = 0 := by
  refine LinearIndependent.coeff_eq_zero_of_disjoint_span_image
    (linearIndependent_pow_theta v θ) hLD (disjoint_span_pow_nonunits v θ) a hy ?_
  simp only [map_pow]
  exact h

theorem valuation_pi_lt_one (v : Place k F₀) {π : v.toValuationSubring} (hπ : Irreducible π) :
    v.toValuationSubring.valuation (π : F₀) < 1 := by
  apply v.toValuationSubring.mem_nonunits_iff.mp
  exact ValuationSubring.coe_mem_nonunits_iff.mpr
    ((IsLocalRing.mem_maximalIdeal _).mpr hπ.not_isUnit)

theorem aeval_ne_pi_mul
    (hLD : ∀ (n : ℕ) (f : Fin n → F₀) (c : Fin n → K), LinearIndependent k f →
      ∑ i, algebraMap K F (c i) * algebraMap F₀ F (f i) = 0 → ∀ i, c i = 0)
    (v : Place k F₀) {θ π : v.toValuationSubring} (hπ : Irreducible π) {q : K[X]} (hq0 : q ≠ 0)
    (hqdeg : q.natDegree < (minpoly k (IsLocalRing.residue _ θ)).natDegree)
    {r₀ : F} (hr₀ : r₀ ∈ Rv K F v) :
    aeval (ι (θ : F₀)) q ≠ ι (π : F₀) * r₀ := by
  intro eq
  let d := (minpoly k (IsLocalRing.residue _ θ)).natDegree
  have small : ι (π : F₀) * r₀ ∈ Submodule.span K (ι '' (nonunitsSubmodule v : Set F₀)) := by
    have span : r₀ ∈ Submodule.span K (ι '' (v.toValuationSubring : Set F₀)) := by
      rw [← span_image]
      exact hr₀
    clear eq hr₀
    induction span using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨a, ha, rfl⟩ := hz
      rw [← map_mul]
      exact Submodule.subset_span ⟨_, v.toValuationSubring.mul_mem_nonunits
        (v.toValuationSubring.mem_nonunits_iff.mpr (valuation_pi_lt_one v hπ)) ha, rfl⟩
    | zero => rw [mul_zero]; exact zero_mem _
    | add _ _ _ _ ha hb => rw [mul_add]; exact add_mem ha hb
    | smul c _ _ hz => rw [mul_smul_comm]; exact Submodule.smul_mem _ c hz
  have coeff := coeff_eq_zero_of_LD hLD v θ (fun i => q.coeff i) small
    (by rw [← eq, aeval_eq_sum_range' hqdeg, Finset.sum_range
      (fun i => q.coeff i • ι (θ : F₀) ^ i)])
  exact (leadingCoeff_ne_zero.mpr hq0) (coeff (⟨q.natDegree, hqdeg⟩ : Fin d))

end ResiduePowers

end AlgebraicCurve.Place.ConstantExtensionValuationRing

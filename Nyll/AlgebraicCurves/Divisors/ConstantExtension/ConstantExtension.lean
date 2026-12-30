/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Divisors.Maps.Maps

/-! # Changing the constants of places and divisors -/

@[expose] public section

noncomputable section

namespace AlgebraicCurve

section ScalarChange

variable {K K' F' : Type*} [Field K] [Field K'] [Field F']
    [Algebra K K'] [Algebra K' F'] [Algebra K F'] [IsScalarTower K K' F']

namespace Place

/-- Reuse a place's local ring with a different parameter field. -/
def withConstants {k E L : Type*} [Field k] [Field E] [Field L]
    [Algebra k L] [Algebra E L] (p : Place k L)
    (inside : ∀ a : E, algebraMap E L a ∈ p.toValuationSubring) : Place E L :=
  ⟨p.toValuationSubring, inside, p.ne_top', p.isPrincipalIdealRing'⟩

/-- Regard a place over the original constant field. -/
def forgetConstants (w : Place K' F') : Place K F' :=
  withConstants (E := K) w (fun a => by
    rw [IsScalarTower.algebraMap_apply K K' F']
    exact w.algebraMap_mem' _)

@[simp] theorem forgetConstants_toValuationSubring (w : Place K' F') :
    (w.forgetConstants (K := K)).toValuationSubring = w.toValuationSubring := rfl

theorem forgetConstants_injective :
    Function.Injective (forgetConstants (K := K) (K' := K') (F' := F')) :=
  fun _ _ h => toValuationSubring_injective
    (congrArg (fun v : Place K F' => v.toValuationSubring) h)

@[simp] theorem ord_forgetConstants (w : Place K' F') (f : F') :
    (w.forgetConstants (K := K)).ord f = w.ord f := rfl

theorem deg_forgetConstants (W : Place K' F') :
    (W.forgetConstants (K := K)).deg = Module.finrank K K' * W.deg := by
  let p : Place K F' := W.forgetConstants
  let : Algebra K W.toValuationSubring := p.constants.toAlgebra
  have square (a : K) : p.constants a = W.constants (algebraMap K K' a) :=
    Subtype.ext (IsScalarTower.algebraMap_apply K K' F' a)
  have : IsScalarTower K K' W.ResidueField := IsScalarTower.of_algebraMap_eq fun a =>
    congrArg (IsLocalRing.residue W.toValuationSubring) (square a)
  exact (Module.finrank_mul_finrank K K' W.ResidueField).symm

variable (K') in
theorem algebraMap_mem_of_isIntegral [Algebra.IsIntegral K K'] (v : Place K F') (a : K') :
    algebraMap K' F' a ∈ v.toValuationSubring :=
  v.mem_toValuationSubring_of_isIntegral
    (((Algebra.IsIntegral.isIntegral (R := K) a).map (IsScalarTower.toAlgHom K K' F')).tower_top)

variable (K') in
/-- Extend the constants without changing the valuation ring. -/
def extendConstants [Algebra.IsIntegral K K'] (v : Place K F') : Place K' F' :=
  withConstants (E := K') v (v.algebraMap_mem_of_isIntegral K')

@[simp] theorem extendConstants_toValuationSubring [Algebra.IsIntegral K K'] (v : Place K F') :
    (v.extendConstants K').toValuationSubring = v.toValuationSubring := rfl

variable (K K') in
/-- Identify places under an integral extension of constants. -/
def constantFieldEquiv [Algebra.IsIntegral K K'] : Place K F' ≃ Place K' F' :=
  ⟨extendConstants K', forgetConstants, fun _ => toValuationSubring_injective rfl,
    fun _ => toValuationSubring_injective rfl⟩

@[simp] theorem constantFieldEquiv_apply_toValuationSubring [Algebra.IsIntegral K K']
    (v : Place K F') :
    (constantFieldEquiv K K' v).toValuationSubring = v.toValuationSubring := rfl

@[simp] theorem constantFieldEquiv_symm_apply [Algebra.IsIntegral K K'] (w : Place K' F') :
    (constantFieldEquiv K K' (F' := F')).symm w = forgetConstants w := rfl

end Place

end ScalarChange

variable {K K' F F' : Type*} [Field K] [Field K'] [Field F] [Field F']
    [Algebra K K'] [Algebra K' F'] [Algebra K F'] [IsScalarTower K K' F']
    [Algebra K F] [Algebra F F'] [IsScalarTower K F F']
    [Algebra.IsIntegral F F']

namespace Place

variable (F) in
/-- Restrict a place to the original function field. -/
def restrictConstants (w : Place K' F') : Place K F :=
  restrict F (w.forgetConstants (K := K))

@[simp] theorem restrictConstants_toValuationSubring (w : Place K' F') :
    (w.restrictConstants F (K := K)).toValuationSubring =
      w.toValuationSubring.comap (algebraMap F F') := rfl

theorem ord_restrictConstants (w : Place K' F') (f : F) :
    w.ord (algebraMap F F' f) = (w.forgetConstants (K := K)).ramificationIndex F *
      (w.restrictConstants F (K := K)).ord f :=
  (w.forgetConstants (K := K)).ord_restrict f

variable (K') in
theorem restrictConstants_fiber_finite [HasPrincipalDivisors K' F'] (v : Place K F) :
    {w : Place K' F' | w.restrictConstants F (K := K) = v}.Finite := by
  obtain ⟨t, one⟩ := v.exists_ord_eq_one
  apply (HasPrincipalDivisors.finite_setOf_ord_ne_zero (K := K') (algebraMap F F' t)).subset
  intro w hw
  exact (w.forgetConstants (K := K)).ord_algebraMap_ne_zero_of_restrict_eq
    (v := v) (f := t) (by rw [one]; exact one_ne_zero) hw

variable (K' F') in
/-- Places above a given place after extending constants. -/
def fiberConstants [HasPrincipalDivisors K' F'] (v : Place K F) : Finset (Place K' F') :=
  (restrictConstants_fiber_finite K' v).toFinset

@[simp] theorem mem_fiberConstants [HasPrincipalDivisors K' F'] {v : Place K F} {w : Place K' F'} :
    w ∈ fiberConstants K' F' v ↔ w.restrictConstants F (K := K) = v :=
  by simp only [fiberConstants, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]

end Place

variable [HasPrincipalDivisors K' F']

namespace Divisor

variable (K' F') in
/-- Extend a divisor along the constant field extension. -/
def pullbackConstants : Divisor K F →+ Divisor K' F' :=
  weightedPull (fun w : Place K' F' => w.restrictConstants F (K := K))
    (fun w => (w.forgetConstants (K := K)).ramificationIndex F)
    (Place.fiberConstants K' F') (fun _ _ => Place.mem_fiberConstants)

variable (K' F') in
/-- Extend an integral multiple of a single place. -/
def pullbackConstantsSingleHom (v : Place K F) : ℤ →+ Divisor K' F' :=
  (pullbackConstants K' F').comp (Finsupp.singleAddHom v)

theorem pullbackConstants_single (v : Place K F) (n : ℤ) :
    pullbackConstants K' F' (Finsupp.single v n) =
      ∑ w ∈ Place.fiberConstants K' F' v,
        Finsupp.single w (n * (w.forgetConstants (K := K)).ramificationIndex F) :=
  weightedPull_single (fun w : Place K' F' => w.restrictConstants F (K := K))
    (fun w => (w.forgetConstants (K := K)).ramificationIndex F)
    (Place.fiberConstants K' F') (fun _ _ => Place.mem_fiberConstants) v n

theorem pullbackConstants_apply (D : Divisor K F) (w : Place K' F') :
    pullbackConstants K' F' D w = (w.forgetConstants (K := K)).ramificationIndex F *
      D (w.restrictConstants F (K := K)) := rfl

theorem pullbackConstants_single_apply_of_restrict_eq {v : Place K F} {w : Place K' F'}
    (hw : w.restrictConstants F (K := K) = v) (n : ℤ) :
    pullbackConstants K' F' (Finsupp.single v n) w =
      n * (w.forgetConstants (K := K)).ramificationIndex F := by
  rw [pullbackConstants_apply, hw, Finsupp.single_eq_same, mul_comm]

theorem pullbackConstants_single_apply_of_restrict_ne {v : Place K F} {w : Place K' F'}
    (hw : w.restrictConstants F (K := K) ≠ v) (n : ℤ) :
    pullbackConstants K' F' (Finsupp.single v n) w = 0 := by
  rw [pullbackConstants_apply, Finsupp.single_eq_of_ne hw, mul_zero]

theorem pullbackConstants_apply_eq_ord {f : F} {D : Divisor K F}
    (hD : ∀ v : Place K F, D v = v.ord f) (w : Place K' F') :
    pullbackConstants K' F' D w = w.ord (algebraMap F F' f) := by
  rw [pullbackConstants_apply, hD]
  exact (w.ord_restrictConstants (K := K) f).symm

theorem isPrincipal_pullbackConstants {D : Divisor K F} (hD : D.IsPrincipal) :
    (pullbackConstants K' F' D).IsPrincipal :=
  Exists.elim hD fun x hx => ⟨algebraMap F F' x, (map_ne_zero _).mpr hx.1,
    pullbackConstants_apply_eq_ord hx.2⟩

theorem pullbackConstants_mem_principal {D : Divisor K F}
    (hD : D ∈ principal (K := K) (F := F)) :
    pullbackConstants K' F' D ∈ principal (K := K') (F := F') :=
  mem_principal.mpr (isPrincipal_pullbackConstants (mem_principal.mp hD))

end Divisor

variable (K K' F F') in
/-- Induced map on divisor classes. -/
def Pic.baseChange : Pic K F →+ Pic K' F' :=
  QuotientAddGroup.lift _
    ((QuotientAddGroup.mk' _).comp (Divisor.pullbackConstants K' F'))
    (fun _ h => (QuotientAddGroup.eq_zero_iff _).mpr (Divisor.pullbackConstants_mem_principal h))

@[simp] theorem Pic.baseChange_mk (D : Divisor K F) :
    Pic.baseChange K K' F F' (QuotientAddGroup.mk D) =
      QuotientAddGroup.mk (Divisor.pullbackConstants K' F' D) := rfl

variable (K K' F F') in
/-- Degree compatibility under extension of constants. -/
class ConstantFieldDegreeFormula : Prop where
  /-- The degree of a divisor is preserved by pullback. -/
  degree_pullbackConstants (D : Divisor K F) :
    Divisor.degree (Divisor.pullbackConstants K' F' D) = Divisor.degree D

theorem Divisor.pullbackConstants_mem_degZero [ConstantFieldDegreeFormula K K' F F']
    {D : Divisor K F} (hD : D ∈ Divisor.degZero (K := K) (F := F)) :
    Divisor.pullbackConstants K' F' D ∈ Divisor.degZero (K := K') (F := F') :=
  Divisor.mem_degZero.mpr
    ((ConstantFieldDegreeFormula.degree_pullbackConstants D).trans (Divisor.mem_degZero.mp hD))

end AlgebraicCurve

/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Horizontal.MonomialValue
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.RingTheory.Noetherian.Basic
import Nyll.ValuedFieldTheory.Valuation.Subring.AlgebraicCoarsening

/-!
# Integral coordinates on coarsenings

The value group of a coarsening of a full-rank place is free of finite
rank. This remains true upon restriction to an arbitrary subfield.
-/

@[expose] public section

noncomputable section

namespace Nyll.NeukirchUchida.Horizontal

open IsLocalRing Module

variable {K L : Type*} [Field K] [Field L] {d : ℕ} {V : ValuationSubring K}

/-- A choice of integral coordinates for the value group. -/
structure ValueBasis (V : ValuationSubring K) (d : ℕ) where
  /-- Additive value in the given coordinates. -/
  value : Additive Kˣ →ₗ[ℤ] (Fin d → ℤ)
  /-- Every tuple is achieved. -/
  surjective : Function.Surjective value
  /-- Exactly the valuation units have trivial value. -/
  zero_iff : ∀ a : Kˣ, value (Additive.ofMul a) = 0 ↔ a ∈ V.unitGroup

private def valLinear (W : ValuationSubring K) :
    Additive Kˣ →ₗ[ℤ] Additive W.ValueGroupˣ :=
  (Units.map W.valuation.toMonoidWithZeroHom.toMonoidHom).toAdditive.toIntLinearMap

private theorem valLinear_zero (W : ValuationSubring K) (a : Kˣ) :
    valLinear W (Additive.ofMul a) = 0 ↔ a ∈ W.unitGroup := by
  change Units.map W.valuation.toMonoidWithZeroHom.toMonoidHom a = 1 ↔ _
  rw [Units.ext_iff, W.mem_unitGroup_iff]
  rfl

private theorem basis_of_fg {M : Type*} [AddCommGroup M] [IsTorsionFree ℤ M]
    (f : Additive Kˣ →ₗ[ℤ] M) (hf : f.range.FG)
    (hz : ∀ a : Kˣ, f (Additive.ofMul a) = 0 ↔ a ∈ V.unitGroup) :
    ∃ r, Nonempty (ValueBasis V r) := by
  have : Module.Finite ℤ f.range := Module.Finite.iff_fg.mpr hf
  let e := (finBasis ℤ f.range).equivFun
  refine ⟨_, ⟨⟨e.toLinearMap.comp f.rangeRestrict,
    e.surjective.comp f.surjective_rangeRestrict, fun a ↦ ?_⟩⟩⟩
  rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, map_eq_zero_iff _ e.injective,
    ← hz, Subtype.ext_iff]
  rfl

variable [CharZero K] [Algebra.EssFiniteType ℚ K] [CharZero (ResidueField V)]

/-- A full-rank family makes every restricted coarsening have free,
finitely generated value group. -/
theorem ValueIndependent.valueBasis {x : Fin d → Kˣ}
    (h : ValueIndependent V x) (hd : Algebra.trdeg ℚ K ≤ d)
    {W : ValuationSubring K} (hle : V ≤ W) (f : L →+* K) :
    ∃ r, Nonempty (ValueBasis (W.comap f) r) := by
  obtain ⟨N, hN, hb⟩ := h.bounded hd
  let u := Units.map f.toMonoidHom
  let v := valLinear W
  let g := N • (v.comp u.toAdditive.toIntLinearMap)
  have hg (a : Lˣ) : g (Additive.ofMul a) = v (Additive.ofMul (u a ^ N)) := by
    rw [ofMul_pow, map_nsmul]
    rfl
  apply basis_of_fg g
  · refine (Submodule.fg_span (R := ℤ) (Set.finite_range
      (fun i ↦ v (Additive.ofMul (x i))))).of_le ?_
    rintro _ ⟨a, rfl⟩
    obtain ⟨e, he⟩ := hb (u a.toMul)
    have hu := (valLinear_zero W _).mpr (ValuationSubring.unitGroup_le_unitGroup.mpr hle he)
    rw [ofMul_div, map_sub, sub_eq_zero] at hu
    rw [show a = Additive.ofMul a.toMul from rfl, hg, hu, ofMul_prod, map_sum]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    rw [ofMul_zpow, map_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self _))
  intro a
  rw [hg, valLinear_zero, W.mem_unitGroup_iff, Units.val_pow_eq_pow_val, map_pow,
    pow_eq_one_iff_of_nonneg zero_le hN.ne']
  exact (W.valuation_comap_isEquiv f).eq_one_iff_eq_one

end Nyll.NeukirchUchida.Horizontal

/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Horizontal.Refinement

/-!
# Even valuation of a square class

A square class has even value if it has a unit representative. This
definition applies to valuations of arbitrary rank. Restriction to a
subfield and refinement by a place of the residue field both respect it.
-/

@[expose] public section

namespace Nyll.NeukirchUchida.Horizontal

open ValuationSubring IsLocalRing

variable {k F E : Type*} [Field k] [Field F] [Field E]

/-- A square class is represented by a unit at the given valuation. -/
def EvenAt (V : ValuationSubring F) (x : Fˣ) : Prop :=
  ∃ y : Fˣ, x * y ^ 2 ∈ V.unitGroup

/-- The square class has even value at every valuation trivial on the ground field. -/
def EverywhereEven (k : Type*) [Field k] [Algebra k F] (x : Fˣ) : Prop :=
  ∀ V : ValuationSubring F, V.valuation.IsTrivialOn k → EvenAt V x

variable {V : ValuationSubring F} {x y : Fˣ}

theorem EvenAt.div (hx : EvenAt V x) (hy : EvenAt V y) : EvenAt V (x / y) := by
  obtain ⟨a, ha⟩ := hx
  obtain ⟨b, hb⟩ := hy
  exact ⟨a / b, by rw [div_pow, div_mul_div_comm]; exact V.unitGroup.div_mem ha hb⟩

theorem EvenAt.mul_sq (hx : EvenAt V x) (y : Fˣ) : EvenAt V (x * y ^ 2) := by
  obtain ⟨a, ha⟩ := hx
  refine ⟨y⁻¹ * a, ?_⟩
  rwa [mul_pow, inv_pow, mul_assoc, mul_inv_cancel_left]

private theorem unit_iff (V : ValuationSubring F) (x : Fˣ) :
    x ∈ V.unitGroup ↔ (x : F) ∈ V ∧ ((x⁻¹ : Fˣ) : F) ∈ V := by
  rw [mem_unitGroup_iff, le_antisymm_iff, V.valuation_le_one_iff, Units.val_inv_eq_inv_val,
    V.valuation.one_le_val_iff x.ne_zero, V.valuation_le_one_iff]

theorem EvenAt.map (f : F →+* E) (W : ValuationSubring E) (hx : EvenAt (W.comap f) x) :
    EvenAt W (Units.map f.toMonoidHom x) := by
  obtain ⟨y, hy⟩ := hx
  refine ⟨Units.map f.toMonoidHom y, ?_⟩
  rw [← map_pow, ← map_mul, unit_iff, ← map_inv]
  exact (unit_iff (W.comap f) _).mp hy

variable [Algebra k F]

theorem EverywhereEven.div (hx : EverywhereEven k x) (hy : EverywhereEven k y) :
    EverywhereEven k (x / y) :=
  fun V h ↦ (hx V h).div (hy V h)

theorem EverywhereEven.mul_sq (hx : EverywhereEven k x) (y : Fˣ) :
    EverywhereEven k (x * y ^ 2) :=
  fun V h ↦ (hx V h).mul_sq y

theorem EverywhereEven.map [Algebra k E] (hx : EverywhereEven k x) (f : F →ₐ[k] E) :
    EverywhereEven k (Units.map f.toMonoidHom x) := by
  intro W hW
  apply EvenAt.map f.toRingHom W
  apply hx
  refine Valuation.IsTrivialOn.of_le_one _ fun t ↦ ?_
  rw [valuation_le_one_iff]
  change f (algebraMap k F t) ∈ W
  rw [f.commutes]
  exact W.algebraMap_mem_of_isTrivialOn t

private theorem unit_refines (U : ValuationSubring F) (W : ValuationSubring (ResidueField V))
    (he : ∀ a : V, (a : F) ∈ U ↔ residue V a ∈ W)
    (x : V.unitGroup) (hx : x.val ∈ U.unitGroup) :
    V.unitGroupToResidueFieldUnits x ∈ W.unitGroup := by
  rw [unit_iff] at hx ⊢
  rw [← map_inv]
  exact ⟨(he (V.unitGroupMulEquiv x)).mp hx.1, (he (V.unitGroupMulEquiv x⁻¹)).mp hx.2⟩

/-- Even value for a refinement implies even value after reduction at the
coarser place, provided the element is a unit there. -/
theorem EvenAt.residue (U : ValuationSubring F) (W : ValuationSubring (ResidueField V))
    (h : U ≤ V) (he : ∀ a : V, (a : F) ∈ U ↔ residue V a ∈ W)
    (x : V.unitGroup) (hx : EvenAt U x.val) :
    EvenAt W (V.unitGroupToResidueFieldUnits x) := by
  obtain ⟨y, hy⟩ := hx
  have hd : y ∈ V.unitGroup := by
    have hxy : x.val * y ^ 2 ∈ V.unitGroup := unitGroup_le_unitGroup.mpr h hy
    have hv : V.valuation x.val = 1 := x.property
    rw [mem_unitGroup_iff, Units.val_mul, Units.val_pow_eq_pow_val, map_mul, map_pow, hv,
      one_mul] at hxy
    rw [mem_unitGroup_iff]
    exact (sq_eq_sq₀ zero_le zero_le).mp (hxy.trans (one_pow 2).symm)
  refine ⟨V.unitGroupToResidueFieldUnits ⟨y, hd⟩, ?_⟩
  rw [← map_pow, ← map_mul]
  exact unit_refines U W he _ hy

end Nyll.NeukirchUchida.Horizontal

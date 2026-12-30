/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Horizontal.ResidueExtension
public import Mathlib.Algebra.Module.Submodule.Defs

/-! # Reducing a multiplicative subgroup through a restricted valuation -/

public section

namespace Nyll.NeukirchUchida.Positive

open IsLocalRing
open scoped Horizontal

variable {R E : Type*} [Field R] [Field E] [Algebra R E] (V : ValuationSubring E)
    {T : Submodule ℤ (Additive Rˣ)}

local notation "W" => V.comap (algebraMap R E)

/-- Reduction of an integral multiplicative family factors through the
residue field of the restricted place. The witness records its actual
representative in the rational subfield. -/
theorem exists_norm_reduction (ht : ∀ t : T, t.val.toMul ∈ (W).unitGroup) :
    ∃ v : T →ₗ[ℤ] Additive (ResidueField V)ˣ,
      ∀ t, ∃ b : W, (b : R) = (t.val.toMul : R) ∧ IsUnit b ∧
        ((v t).toMul : ResidueField V) =
          algebraMap (ResidueField W) (ResidueField V) (residue W b) := by
  let f : T →+ Additive (W).unitGroup :=
    { toFun t := Additive.ofMul ⟨t.val.toMul, ht t⟩
      map_zero' := rfl
      map_add' _ _ := rfl }
  let r := (algebraMap (ResidueField W) (ResidueField V)).comp (residue W)
  let h := (Units.map r.toMonoidHom).comp (W).unitGroupMulEquiv.toMonoidHom
  refine ⟨(h.toAdditive.comp f).toIntLinearMap, fun t ↦ ?_⟩
  let b := (W).unitGroupMulEquiv ⟨t.val.toMul, ht t⟩
  exact ⟨b, rfl, b.isUnit, rfl⟩

end Nyll.NeukirchUchida.Positive

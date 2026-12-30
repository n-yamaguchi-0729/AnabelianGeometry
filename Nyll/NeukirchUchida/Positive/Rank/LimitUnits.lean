/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.Rank.RelativeConstants
public import Nyll.NeukirchUchida.Positive.Rank.ModuloPowers

/-! # Ratios with algebraic reduction along a family of places -/

@[expose] public section

namespace Nyll.NeukirchUchida.Positive

open Filter IsLocalRing IntermediateField
open scoped Horizontal
open Horizontal (fiberConstants limitRing unit_at_iff)

variable {ι L B : Type*} [Field L] [Field B] [Algebra L B]
    {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) L]
    (F : IntermediateField (ZMod p) L)

/-- Reduction to a nonzero relative constant, allowing algebraic
extensions both of the base field and of the coefficient field. -/
def ConstantUnit (W : ValuationSubring B) (x : B) : Prop :=
  letI := fibreAlgebra F W
  ∃ h : x ∈ W, IsUnit (⟨_, h⟩ : W) ∧ IsAlgebraic
    (fiberConstants F (W.comap (algebraMap L B))) (residue W ⟨_, h⟩)

variable [IsAlgClosure L B] {u : Ultrafilter ι} (Z : ι → ValuationSubring B)
    (ha : Algebra.IsAlgebraic
      (ResidueField (((limitRing u Z).comap (algebraMap L B)).comap (algebraMap F L)))
      (ResidueField ((limitRing u Z).comap (algebraMap L B))))

include ha in
/-- A unit at the limit reduces to a relative constant almost everywhere. -/
theorem limit_constant_unit {x : Bˣ} (h : x ∈ (limitRing u Z).unitGroup) :
    ∀ᶠ i in u, ConstantUnit F (Z i) x := by
  have : CharP L p := charP_of_injective_ringHom (algebraMap (ZMod p) L).injective p
  have hh := eventual_fibre_constant F p Z ha (unit_at_iff.mp h).1
  filter_upwards [hh, Horizontal.limit_unit h] with i hi hu
  obtain ⟨hx, hc⟩ := hi
  refine ⟨hx, ?_, hc⟩
  exact ((Z i).valuation_eq_one_iff ⟨_, hx⟩).mpr (((Z i).mem_unitGroup_iff _).mp hu)

include ha in
/-- In any algebraic extension one can simultaneously correct each
ratio by an `ℓ`-th power so that the ratios are units at the limit.
Every finite set of these corrections works on a common large set. -/
theorem constant_unit_subsequence [Algebra.EssFiniteType (ZMod p) L]
    (D : IntermediateField L B) (ℓ : ℕ) [Fact ℓ.Prime] (y : ℕ → Dˣ) :
    ∃ (f : ℕ ↪ ℕ) (a : ℕ → Dˣ), ∀ n,
      ∀ᶠ i in u, ConstantUnit F (Z i)
        (algebraMap D B ((y (f n) / y (f 0) * a n ^ ℓ : Dˣ) : D)) := by
  let _ := ((algebraMap L D).comp (algebraMap (ZMod p) L)).toAlgebra
  have : IsScalarTower (ZMod p) L D := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : FinTrdeg (ZMod p) D := FinTrdeg.trans (ZMod p) L D
  obtain ⟨f, hf⟩ := divisible_subsequence ((limitRing u Z).comap (algebraMap D B))
    ℓ (ZMod p) y
  choose a ha' using hf
  refine ⟨f, a, fun n ↦ ?_⟩
  let b := y (f n) / y (f 0) * a n ^ ℓ
  have hb : Units.map (algebraMap D B).toMonoidHom b ∈ (limitRing u Z).unitGroup := by
    refine unit_at_iff.mpr ⟨(unit_at_iff.mp (ha' n)).1, ?_⟩
    change (algebraMap D B (b : D))⁻¹ ∈ limitRing u Z
    rw [← map_inv₀]
    exact (unit_at_iff.mp (ha' n)).2
  exact limit_constant_unit F Z ha hb

end Nyll.NeukirchUchida.Positive

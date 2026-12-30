/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.Rank.GeometricResidues
public import Nyll.NeukirchUchida.Positive.AperiodicResidue

/-! # Geometric Kummer powers at constant reductions -/

public section

namespace Nyll.NeukirchUchida.Positive

open IsLocalRing IntermediateField
open scoped Horizontal

variable {K A : Type*} [Field K] [Field A] [Algebra K A]
    {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) A] (U : ValuationSubring A)

local notation "C" => algebraicClosure (ZMod p) A
local notation "D" => constantExtension (ZMod p) K A
local notation "Ω" => ResidueField U
local notation "S" => perfectClosure (ResidueField (U.comap (algebraMap D A))) Ω

/-- The value of a regular element of the geometric field belongs
to the residue of that field and hence to its perfection. -/
theorem geometric_value_mem (a : D) (ha : algebraMap D A a ∈ U) :
    residue U ⟨_, ha⟩ ∈ S := by
  let V := U.comap (algebraMap D A)
  exact IntermediateField.algebraMap_mem S (residue V ⟨a, ha⟩)

variable [IsAlgClosed A]

/-- A periodic element of the residue closure has roots of every
positive degree in the geometric residue field. -/
theorem periodic_geometric_root {x : Ω} (hx : ¬ Aperiodic p x)
    {ℓ : ℕ} (hℓ : 0 < ℓ) : ∃ z ∈ S, z ^ ℓ = x := by
  have : IsAlgClosed C := IsAlgClosure.isAlgClosed (ZMod p)
  let i := constantReduction (ZMod p) U
  let _ : Algebra C Ω := i.toAlgebra
  let _ : Algebra (ZMod p) Ω := (i.comp (algebraMap (ZMod p) C)).toAlgebra
  have : IsScalarTower (ZMod p) C Ω := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have hm : x ∈ algebraicClosure C Ω :=
    mem_algebraicClosure_iff.mpr (((not_aperiodic_iff (ZMod p)).mp hx).tower_top C)
  rw [IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic (algebraicClosure C Ω)] at hm
  obtain ⟨a, ha⟩ := mem_bot.mp hm
  obtain ⟨b, hb⟩ := IsAlgClosed.exists_pow_nat_eq a hℓ
  let c : D := ⟨b, subset_adjoin K _ b.property⟩
  refine ⟨i b, geometric_value_mem U c (integral_constant (ZMod p) U b), ?_⟩
  rw [← map_pow, hb]
  exact ha

/-- Removing a periodic numerator and the invertible Kummer exponent
turns a transported power relation into an actual power in the
perfected geometric residue field. -/
theorem geometric_root_of_ratio {a x : Ω} (ha : a ∈ S)
    (hx : ¬ Aperiodic p x) (hn : x ≠ 0) {ℓ r : ℕ} (hℓ : 0 < ℓ) (hr : r.Coprime ℓ)
    {z : Ω} (hz : z ∈ S) (he : z ^ ℓ = x / a ^ r) : ∃ y ∈ S, y ^ ℓ = a := by
  obtain ⟨w, hw, hwe⟩ := periodic_geometric_root (K := K) U hx hℓ
  let b : S := ⟨a, ha⟩
  have hb : b ∈ Set.range (· ^ ℓ : S → S) := by
    apply (pow_mem_range_pow_of_coprime hr b).mp
    refine ⟨⟨w / z, div_mem hw hz⟩, Subtype.ext ?_⟩
    change (w / z) ^ ℓ = a ^ r
    rw [div_pow, hwe, he, div_div_cancel₀ hn]
  obtain ⟨y, hy⟩ := hb
  exact ⟨y, y.property, congrArg Subtype.val hy⟩

end Nyll.NeukirchUchida.Positive

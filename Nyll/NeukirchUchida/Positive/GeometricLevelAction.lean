/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.GeometricFixedModel

/-! # The geometric part of each open level fixes the opposite image -/

public section

namespace Nyll.NeukirchUchida.Positive

open IntermediateField

variable {K L A B : Type*} [Field K] [Field L] [Field A] [Field B]
    [Algebra K A] [Algebra L B] [IsAlgClosure K A] [IsAlgClosure L B]
    {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) A]
    [Algebra (ZMod p) K] [Algebra (ZMod p) L]
    [Algebra.EssFiniteType (ZMod p) K] [Algebra.EssFiniteType (ZMod p) L]
    {φ : Gal(A/K) ≃ₜ* Gal(B/L)} {e : B ≃+* A}
    {H : OpenSubgroup Gal(A/perfectClosure K A)}

local notation "F" => fixedField H.toSubgroup
local notation "D" => imageFixedField (onPerfections φ) H
local notation "G" => IntermediateField.fixingSubgroup (constantExtension (ZMod p) K A)

/-- A geometric conjugate bound forces one-sided preservation of the
stabilizer at the given open level, on its geometric subgroup. -/
theorem GeometricLevelBound.fixed_on_geometric (hb : GeometricLevelBound p φ e H)
    (x : D) {g : Gal(A/K)} (hg : g ∈ G) (hh : (perfectionGalois K A).symm g ∈ H) :
    g (e x) = e x := by
  obtain ⟨M, _, _, _, _, _, _, _, _, -⟩ :=
    exists_embedded_level_model H (s := ∅) Set.finite_empty
  have hy (y : M) : g (algebraMap M A y) = algebraMap M A y := by
    rw [IsScalarTower.algebraMap_apply M F A]
    exact (mem_fixedField_iff _ _).mp (algebraMap M F y).property
      ((perfectionGalois K A).symm g) hh
  let E := constantExtension (ZMod p) M A
  have hE (z : E) : g (algebraMap E A z) = algebraMap E A z := by
    obtain ⟨z, hz⟩ := z
    change g z = z
    induction hz using adjoin_induction with
    | mem a ha => exact (mem_fixingSubgroup_iff _ _).mp hg _ (subset_adjoin K _ ha)
    | algebraMap y => exact hy y
    | add a b _ _ ha hb => rw [map_add, ha, hb]
    | mul a b _ _ ha hb => rw [map_mul, ha, hb]
    | inv a _ ha => rw [map_inv₀, ha]
  let u : Gal(A/E) := AlgEquiv.ofCommutes g.toRingEquiv hE
  exact fixes_perfection u ⟨_, hb.mem_geometric_model M x⟩

end Nyll.NeukirchUchida.Positive

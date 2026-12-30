/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Local.Numbering

/-! # Recovering lower numbering without a field isomorphism -/

public section

namespace Nyll.NeukirchUchida.Local

open LocalFieldTheory RamificationTheory RamificationTheory.LocalField
open RamificationTheory.HilbertRamification.Higher
open RamificationTheory.DiscreteValuationField.AntitoneNormalSubgroupFiltration

variable {K L E F : Type*} [Field K] [Field L] [Field E] [Field F]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    [Algebra K E] [Algebra L F] [FiniteDimensional K E] [FiniteDimensional L F]
    [IsGalois K E] [IsGalois L F]

local notation "U" => integralLower K E
local notation "V" => integralLower L F

variable {ψ : Gal(E/K) ≃* Gal(F/L)}
    (h : ∀ t : ℝ, (localUpperRamificationGroup K E t).map ψ.toMonoidHom =
      localUpperRamificationGroup L F t)

private theorem card_map_eq {G G' : Type*} [Group G] [Group G'] {ψ : G ≃* G'}
    {H : Subgroup G} {J : Subgroup G'}
    (he : H.map ψ.toMonoidHom = J) : Nat.card H = Nat.card J :=
  Nat.card_congr ((ψ.subgroupMap H).trans (MulEquiv.subgroupCongr he)).toEquiv

include h in
private theorem lower_at_zero : ((U).lower 0).map ψ.toMonoidHom = (V).lower 0 := by
  change (localLowerRamificationGroup K E ↑(0 : ℕ)).map ψ.toMonoidHom =
    localLowerRamificationGroup L F ↑(0 : ℕ)
  rw [Nat.cast_zero, ← upper_at_herbrand K E, ← upper_at_herbrand L F,
    herbrandFunction_zero, herbrandFunction_zero, h]

include h in
private theorem recover_step (n : ℕ) (hn : (U).herbrandValueNat n = (V).herbrandValueNat n) :
    ((U).lower (n + 1)).map ψ.toMonoidHom = (V).lower (n + 1) := by
  have he : (U).herbrandFunction n = (V).herbrandFunction n := by
    rw [herbrandFunction_nat, herbrandFunction_nat, hn]
  have hs : (n : ℝ) < ↑(n + 1 : ℕ) := Nat.cast_lt.mpr (Nat.lt_succ_self _)
  let t := min ((U).herbrandFunction ↑(n + 1 : ℕ)) ((V).herbrandFunction ↑(n + 1 : ℕ))
  have ht : (U).herbrandFunction n < t :=
    lt_min ((U).herbrandFunction_strictMono hs) (he.trans_lt ((V).herbrandFunction_strictMono hs))
  rw [← upper_on_step K E n ht (min_le_left _ _),
    ← upper_on_step L F n (he.symm.trans_lt ht) (min_le_right _ _), h]

include h in
/-- The change of numbering is determined by the upper filtration alone.
At each stage a common index in the next interval identifies the next
lower group before its order is used to compute the next slope. -/
theorem herbrand_of_upper :
    (U).herbrandFunction = (V).herbrandFunction := by
  have h₀ := card_map_eq (lower_at_zero h)
  have hn (n : ℕ) : (U).herbrandValueNat n = (V).herbrandValueNat n := by
    induction n with
    | zero => rw [herbrandValueNat_zero, herbrandValueNat_zero]
    | succ n ih =>
      have h₁ := card_map_eq (recover_step h n ih)
      rw [herbrandValueNat_succ, herbrandValueNat_succ, ih]
      unfold herbrandSlope
      rw [h₀, h₁]
  apply funext
  apply herbrandFunction_eq_of_card_lower_eq
  rintro (_ | n)
  · exact h₀
  exact card_map_eq (recover_step h n (hn n))

include h in
/-- Recovery at every real lower index. -/
theorem lower_of_upper (s : ℝ) :
    (localLowerRamificationGroup K E s).map ψ.toMonoidHom =
      localLowerRamificationGroup L F s := by
  rw [← upper_at_herbrand K E, ← upper_at_herbrand L F, herbrand_of_upper h, h]

/-- The lower and upper preservation conditions agree on any finite
Galois quotients. Neither condition mentions a field isomorphism. -/
theorem upper_iff_lower :
    (∀ t : ℝ, (localUpperRamificationGroup K E t).map ψ.toMonoidHom =
      localUpperRamificationGroup L F t) ↔
    ∀ t : ℝ, (localLowerRamificationGroup K E t).map ψ.toMonoidHom =
      localLowerRamificationGroup L F t := by
  refine ⟨fun hh ↦ lower_of_upper hh, fun hh t ↦ ?_⟩
  have he := herbrandFunction_eq_of_card_lower_eq (U) (V)
    (fun n ↦ card_map_eq (hh n))
  obtain ⟨s, rfl⟩ := (U).herbrandFunction_surjective t
  rw [upper_at_herbrand, he, upper_at_herbrand, hh]

end Nyll.NeukirchUchida.Local

/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Local.Absolute

/-! # Upper ramification jumps of matched finite quotients -/

public section

namespace Nyll.NeukirchUchida.Local

open RamificationTheory.LocalField GaloisLevel

variable {K L : Type*} [Field K] [Field L]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]

local notation "S" => SeparableClosure K
local notation "T" => SeparableClosure L
local notation "U" => separableLocalUpperRamificationGroup

variable {φ : Gal(SeparableClosure K/K) ≃ₜ* Gal(SeparableClosure L/L)}

variable {E : FiniteGaloisIntermediateField K (SeparableClosure K)}
    {F : FiniteGaloisIntermediateField L (SeparableClosure L)}

/-- The right-limit subgroup is carried to the right-limit subgroup. -/
theorem PreservesUpper.map_finite_after (h : PreservesUpper φ) (m : Matches φ E F) (t : ℝ) :
    (localUpperRamificationGroupAfter K E t).map m.equiv.toMonoidHom =
      localUpperRamificationGroupAfter L F t := by
  unfold localUpperRamificationGroupAfter
  rw [Subgroup.map_iSup]
  exact iSup_congr (fun s ↦ h.map_finite m s.val)

/-- Jump sets are preserved with the actual indices in the upper numbering. -/
theorem PreservesUpper.jump_iff (h : PreservesUpper φ) (m : Matches φ E F) (t : ℝ) :
    IsLocalUpperRamificationJump K E t ↔ IsLocalUpperRamificationJump L F t := by
  unfold IsLocalUpperRamificationJump
  rw [← h.map_finite m, ← h.map_finite_after m]
  exact (Subgroup.map_injective m.equiv.injective).ne_iff.symm

/-- The orders of the groups on both sides of a break are recovered from
the corresponding finite quotient and the filtered absolute group. -/
theorem PreservesUpper.card_finite (h : PreservesUpper φ) (m : Matches φ E F) (t : ℝ) :
    Nat.card (localUpperRamificationGroup K E t) = Nat.card (localUpperRamificationGroup L F t) ∧
    Nat.card (localUpperRamificationGroupAfter K E t) =
      Nat.card (localUpperRamificationGroupAfter L F t) := by
  constructor
  · exact Nat.card_congr ((m.equiv.subgroupMap _).trans
      (MulEquiv.subgroupCongr (h.map_finite m t))).toEquiv
  exact Nat.card_congr ((m.equiv.subgroupMap _).trans
    (MulEquiv.subgroupCongr (h.map_finite_after m t))).toEquiv

end Nyll.NeukirchUchida.Local

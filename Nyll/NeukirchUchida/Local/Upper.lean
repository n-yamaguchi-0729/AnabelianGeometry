/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Local.RecoverLower

/-! # Change of local base and Herbrand numbering -/

public section

namespace Nyll.NeukirchUchida.Local

open LocalFieldTheory RamificationTheory RamificationTheory.LocalField
open RamificationTheory.HilbertRamification.Higher

variable {K L E F : Type*} [Field K] [Field L] [Field E] [Field F]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    [Algebra K E] [Algebra L F] [FiniteDimensional K E] [FiniteDimensional L F]
    [IsGalois K E] [IsGalois L F]

variable (e : F ≃+* E) (φ : Gal(E/K) ≃* Gal(F/L))
    (he : ∀ (g : Gal(E/K)) (x : F), e (φ g x) = g (e x))

include e he in
/-- An equivariant field isomorphism carries the actual lower filtration to
the lower filtration at the same indices. -/
theorem map_lower (t : ℝ) :
    (localLowerRamificationGroup K E t).map φ.toMonoidHom =
      localLowerRamificationGroup L F t := by
  ext h
  rw [Subgroup.mem_map_equiv, lower_iff e _ _ (he (φ.symm h)), φ.apply_symm_apply]

include e he in
/-- Equality of the lower group orders makes the Herbrand functions, hence
also the changes of numbering, identical. -/
theorem map_upper (t : ℝ) :
    (localUpperRamificationGroup K E t).map φ.toMonoidHom =
      localUpperRamificationGroup L F t :=
  upper_iff_lower.mpr (map_lower e φ he) t

end Nyll.NeukirchUchida.Local

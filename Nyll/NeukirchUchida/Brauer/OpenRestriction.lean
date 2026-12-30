/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Brauer.Restriction
public import Nyll.NeukirchUchida.Detection.OpenRestriction

/-! # A local class from the degree formula for the Brauer invariant -/

public section

open ClassFieldTheory.Brauer IntermediateField

namespace Nyll.NeukirchUchida.Detection

universe u
variable {K : Type u} [Field K] [CharZero K] {p : ℕ} [NeZero p] {ζ : Kˣ}

local notation "Ω" => SeparableClosure K

theorem hasLocalClass_of_torsion (hζ : IsPrimitiveRoot ζ p)
    (x : Br K) (hne : x ≠ 0) (hx : p • x = 0)
    (hk : ∀ E : IntermediateField K Ω, [FiniteDimensional K E] →
      p ∣ Module.finrank K E → restrict (algebraMap K E) x = 0) :
    HasLocalClass p Gal(Ω/K) := by
  obtain ⟨c, hc, hc'⟩ := cocycle_of_torsion hζ hx
  refine ⟨c, hc, hc'.zero_iff.not.mp hne, fun U hu ↦ ?_⟩
  let E := fixedField U.toSubgroup
  have : FiniteDimensional K E := finiteDimensional_fixedField_of_isOpen _ U.isOpen
  have hd : p ∣ Module.finrank K E := (openDegree U).symm ▸ hu
  obtain ⟨j, r, hj, hr, he⟩ := open_restriction (p := p) U
  apply he c
  have hz := hc'.restrict (algebraMap K E) j r hj hr hc
  exact hz.zero_iff.mp (hk E hd)

end Nyll.NeukirchUchida.Detection

/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.KummerMap.ResidueClasses

/-! # The specialization square for power classes -/

@[expose] public section

namespace Nyll.NeukirchUchida.KummerMap

open IsLocalRing

variable {F E : Type*} [Field F] [Field E] (U : ValuationSubring F) (V : ValuationSubring E)
    (n : ℕ) [NeZero n]

/-- A residue transport specializes a field transport if the square on unit classes commutes. -/
def Specializes (e : Classes n F ≃* Classes n E)
    (r : Classes n (ResidueField U) ≃* Classes n (ResidueField V)) : Prop :=
  ∀ (x : unitClasses U n) (y : unitClasses V n), e x.val = y.val →
    r (residueClass U n x) = residueClass V n y

namespace Specializes

variable {U V n} {e : Classes n F ≃* Classes n E}
    {r r' : Classes n (ResidueField U) ≃* Classes n (ResidueField V)}

/-- It suffices to check specialization on actual units of the two valuation rings. -/
theorem of_units (h : ∀ (x : Uˣ) (y : Vˣ),
    e (classOf n (Units.map U.subtype.toMonoidHom x)) =
      classOf n (Units.map V.subtype.toMonoidHom y) →
    r (classOf n (Units.map (residue U).toMonoidHom x)) =
      classOf n (Units.map (residue V).toMonoidHom y)) :
    Specializes U V n e r := by
  intro x y he
  obtain ⟨a, rfl⟩ := unitClassOf_surjective U n x
  obtain ⟨b, rfl⟩ := unitClassOf_surjective V n y
  rw [residueClass_apply, residueClass_apply]
  exact h (U.unitGroupMulEquiv a) (V.unitGroupMulEquiv b) he

/-- A field transport carrying unit classes to unit classes uniquely determines
its specialization. -/
theorem unique (h : Specializes U V n e r) (h' : Specializes U V n e r')
    (hu : (unitClasses U n).map e.toMonoidHom ≤ unitClasses V n) : r = r' := by
  apply MulEquiv.ext
  intro a
  obtain ⟨x, rfl⟩ := residueClass_surjective U n a
  let y : unitClasses V n := ⟨e x.val, hu ⟨x.val, x.property, rfl⟩⟩
  exact (h x y rfl).trans (h' x y rfl).symm

/-- A specialization identifies the principal unit classes whenever it identifies
the unit classes. This uses the kernel of reduction in both directions. -/
theorem map_principalClasses (h : Specializes U V n e r)
    (hu : (unitClasses U n).map e.toMonoidHom = unitClasses V n) :
    (principalClasses U n).map e.toMonoidHom = principalClasses V n := by
  ext z
  rw [Subgroup.mem_map_equiv]
  have hm : z ∈ unitClasses V n ↔ e.symm z ∈ unitClasses U n := by
    rw [← hu, Subgroup.mem_map_equiv]
  by_cases hz : z ∈ unitClasses V n
  · let x : unitClasses U n := ⟨e.symm z, hm.mp hz⟩
    let y : unitClasses V n := ⟨z, hz⟩
    change x.val ∈ principalClasses U n ↔ y.val ∈ principalClasses V n
    rw [← residueClass_eq_one_iff, ← residueClass_eq_one_iff,
      ← h x y (e.apply_symm_apply z), map_eq_one_iff r r.injective]
  · exact iff_of_false (fun hx ↦ hz (hm.mpr (principalClasses_le_unitClasses U n hx)))
      (fun hy ↦ hz (principalClasses_le_unitClasses V n hy))

end Specializes

end Nyll.NeukirchUchida.KummerMap

/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.KummerMap.FiniteClasses
public import Nyll.NeukirchUchida.KummerMap.Specializes

/-! # Specialization to finite residue fields -/

public section

namespace Nyll.NeukirchUchida.KummerMap

open IsLocalRing

variable {F E : Type*} [Field F] [Field E] {U : ValuationSubring F} {V : ValuationSubring E}
    {n : ℕ} [NeZero n]

/-- At a multiple of the order of the target residue group, specialization
on power classes determines the actual residue of every matched unit. -/
theorem Specializes.apply_finite {e : Classes n F ≃* Classes n E}
    {f : (ResidueField U)ˣ ≃* (ResidueField V)ˣ}
    (h : Specializes U V n e (Classes.congr n f)) (hn : Nat.card (ResidueField V)ˣ ∣ n)
    {x : U.unitGroup} {y : V.unitGroup}
    (he : e (classOf n x.val) = classOf n y.val) :
    f (U.unitGroupToResidueFieldUnits x) = V.unitGroupToResidueFieldUnits y := by
  have hs := h (unitClassOf U n x) (unitClassOf V n y) he
  rw [residueClass_apply, residueClass_apply, Classes.congr_classOf] at hs
  exact classOf_injective_of_card_dvd hn hs

section Finite

variable [Finite (ResidueField U)] [Finite (ResidueField V)]

/-- Unit-preserving transports with a coherent family of residue specializations
give a unique multiplicative equivalence of the finite residue fields. -/
theorem existsUnique_finite_specialization
    (e : ∀ n : ℕ, [NeZero n] → Classes n F ≃* Classes n E)
    (r : ∀ n : ℕ, [NeZero n] → Classes n (ResidueField U) ≃* Classes n (ResidueField V))
    (hu : ∀ n : ℕ, [NeZero n] → (unitClasses U n).map (e n).toMonoidHom ≤ unitClasses V n)
    (hs : ∀ n : ℕ, [NeZero n] → Specializes U V n (e n) (r n))
    (hr : ∀ {m n : ℕ} [NeZero m] [NeZero n] (d : m ∣ n) x, reduce d (r n x) = r m (reduce d x)) :
    ∃! f : (ResidueField U)ˣ ≃* (ResidueField V)ˣ,
      ∀ n : ℕ, [NeZero n] → Specializes U V n (e n) (Classes.congr n f) := by
  obtain ⟨f, hf, h⟩ := existsUnique_finite_lift r hr
  refine ⟨f, ?_, fun g hg ↦ h g ?_⟩
  · intro n _
    rw [← hf]
    exact hs n
  · intro n _
    exact (hs n).unique (hg n) (hu n)

end Finite

end Nyll.NeukirchUchida.KummerMap

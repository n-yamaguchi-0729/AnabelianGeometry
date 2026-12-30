/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ValuedFieldTheory.Ramification.HilbertRamification.InertiaCharacterConjugation

/-!
# Tame conjugation at a finite level

In residue characteristic zero the tame characters detect the full
inertia group. The exponent describing conjugation can be read modulo
any multiple of the order of the given inertia element.
-/

public section

namespace Nyll.NeukirchUchida.Horizontal

open IsLocalRing
open RamificationTheory.HilbertRamification.ValuationSubring

variable {K A : Type*} [Field K] [Field A] [Algebra K A] [FiniteDimensional K A]
    {U : ValuationSubring A} [CharZero (ResidueField U)]

/-- Conjugation of finite inertia is determined by the action on residue
roots of unity. -/
theorem finite_inertia_conjugation (g : U.decompositionSubgroup K) (τ : U.inertiaSubgroup K)
    {m a : ℕ} (hm : τ ^ m = 1)
    (h : ∀ z : ResidueField U, z ^ m = 1 → residueAction K U g z = z ^ a) :
    g * τ.val * g⁻¹ = τ.val ^ a := by
  have ht := valueTrivialInertiaGroup_eq_top_of_finite K U
  let s : valueTrivialInertiaGroup K U := ⟨τ, ht.symm ▸ Subgroup.mem_top _⟩
  let t : valueTrivialInertiaGroup K U :=
    ⟨MulAut.conjNormal g τ, ht.symm ▸ Subgroup.mem_top _⟩
  have hs : s ^ m = 1 := Subtype.ext ((Subgroup.coe_pow _ s m).trans hm)
  suffices t = s ^ a by
    have he : MulAut.conjNormal g τ = τ ^ a :=
      (congrArg Subtype.val this).trans (Subgroup.coe_pow _ s a)
    exact (congrArg Subtype.val he).trans (Subgroup.coe_pow _ τ a)
  apply valueTrivialInertiaCharacterHom_injective_of_residueCharZero K U
  rw [map_pow]
  apply QuotientGroup.monoidHom_ext
  apply QuotientGroup.monoidHom_ext
  apply MonoidHom.ext
  intro x
  let p := QuotientGroup.mk' (baseUnitValueClassSubgroup K U) (QuotientGroup.mk' U.unitGroup x)
  let χ := valueTrivialInertiaCharacterHom K U
  have hp : (χ s p) ^ m = 1 := by
    rw [← MonoidHom.pow_apply, ← map_pow, hs, map_one, MonoidHom.one_apply]
  have hu : (valueTrivialInertiaResidueUnitHom K U s x : ResidueField U) ^ m = 1 := by
    rw [← Units.val_pow_eq_pow_val]
    exact congrArg Units.val hp
  change χ t p = (χ s ^ a) p
  rw [MonoidHom.pow_apply]
  apply Units.ext
  rw [Units.val_pow_eq_pow_val]
  have hc := valueTrivialInertiaResidueUnitHom_conj K U g τ x
  have hd := valueTrivialInertiaResidueUnitHom_decomposition_arg K U s g⁻¹
    (isOfFinOrder_of_finite _) x
  exact hc.trans ((congrArg (fun y ↦ residueAction K U g (y : (ResidueField U)ˣ)) hd).trans
    (h _ hu))

end Nyll.NeukirchUchida.Horizontal

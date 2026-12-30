/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Horizontal.LevelAction
public import Nyll.NeukirchUchida.Rigid.Normalizer

/-! # Rigidity on rank-one places with a pro-2 element -/

public section

namespace Nyll.NeukirchUchida.Horizontal

open Rigid Nyll.NeukirchUchida.Cyclotomic
open scoped Pointwise

variable {K A : Type*} [Field K] [Field A] [Algebra K A] [CharZero K] [IsAlgClosure K A]
    {θ : Gal(A/K) →* Gal(A/K)}

/-- If an injective endomorphism preserves all open subgroups, its action
on a rank-one place agrees with the original action as soon as a nontrivial
pro-2 element fixes the place. -/
theorem action_on_coatom (hi : Function.Injective θ)
    (h : ∀ (H : OpenSubgroup Gal(A/K)) (g : Gal(A/K)), g ∈ H → θ g ∈ H)
    {U : ValuationSubring A} (hu : IsCoatom U) {τ : Gal(A/K)}
    (ht : τ ∈ U.decompositionSubgroup K) (hp : IsPElement 2 τ) (hn : τ ≠ 1)
    (g : Gal(A/K)) : g⁻¹ * θ g ∈ U.decompositionSubgroup K := by
  have hd (V : ValuationSubring A) {t : Gal(A/K)} (ht : t ∈ V.decompositionSubgroup K) :
      θ t ∈ V.decompositionSubgroup K :=
    mem_closed_of_preserves_open (fun H ↦ h H t)
      (RamificationTheory.HilbertRamification.ValuationSubring.decompositionGroup_isClosed K V) ht
  have hp' : IsPElement 2 (θ τ) := by
    intro H
    obtain ⟨n, hn⟩ := hp H
    exact ⟨n, by rw [← map_pow]; exact h H _ hn⟩
  have hn' : θ τ ≠ 1 := fun he ↦ hn (hi (he.trans (map_one θ).symm))
  have hc : g * τ * g⁻¹ ∈ (g • U).decompositionSubgroup K := by
    change (g * τ * g⁻¹) • (g • U) = g • U
    refine (mul_smul (g * τ) g⁻¹ (g • U)).trans ?_
    refine (congrArg ((g * τ) • ·) (inv_smul_smul g U)).trans ?_
    exact (mul_smul g τ U).trans (congrArg (g • ·) (show τ • U = U from ht))
  have hh : θ (g * τ * g⁻¹) • (g • U) = g • U := hd _ hc
  rw [map_mul, map_mul, map_inv] at hh
  have hh := (mul_smul (θ g) (θ τ) ((θ g)⁻¹ • g • U)).symm.trans
    ((mul_smul (θ g * θ τ) (θ g)⁻¹ (g • U)).symm.trans hh)
  have hm : θ τ ∈ ((θ g)⁻¹ • (g • U)).decompositionSubgroup K := eq_inv_smul_iff.mpr hh
  apply (U.decompositionSubgroup K).inv_mem_iff.mp
  change (g⁻¹ * θ g)⁻¹ • U = U
  rw [mul_inv_rev, inv_inv]
  refine (mul_smul (θ g)⁻¹ g U).trans ?_
  exact coatom_unique hp' hn' (smul_coatom _ (smul_coatom g hu)) hu hm (hd U ht)

end Nyll.NeukirchUchida.Horizontal

/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.ArithmeticPlaces.Intertwining

/-!
# Conjugacy from agreement on open normal subgroups

The conjugating elements on distinct finite quotients are chosen independently.
Compactness gives one ambient element that works on every quotient.
-/

public section

namespace Nyll.NeukirchUchida.ArithmeticPlaces

variable {Γ H : Type*} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
    [CompactSpace Γ] [T2Space Γ] [TotallyDisconnectedSpace Γ] [Group H]

/-- For an ambient profinite group admitting two independent regular quadratic
families at every sufficiently small level, it suffices to compare inverse images of
open normal subgroups. The first map must have open image. -/
theorem conjugate_of_openNormal (i j : H →* Γ) (N : OpenNormalSubgroup Γ)
    (hi : N.toSubgroup ≤ i.range)
    (h : ∀ M : OpenNormalSubgroup Γ, M ≤ N → ∀ x, i x ∈ M ↔ j x ∈ M)
    (pairs : ∀ M : OpenNormalSubgroup Γ, M ≤ N → Nonempty (RegularPair M)) :
    ∃ g : Γ, ∀ x, j x = g * i x * g⁻¹ := by
  let S (M : OpenNormalSubgroup Γ) := {g : Γ | ∀ x : H, (j x)⁻¹ * (g * i x * g⁻¹) ∈ M}
  have hd : Directed (· ⊇ ·) S :=
    fun M M' ↦ ⟨M ⊓ M', fun _ hg x ↦ (hg x).1, fun _ hg x ↦ (hg x).2⟩
  have hn (M : OpenNormalSubgroup Γ) : (S M).Nonempty := by
    have hle : M ⊓ N ≤ N := inf_le_right
    obtain ⟨g, hg⟩ := conjugate_mod_openNormal (N := M ⊓ N) i j
      (fun _ hx ↦ hi (hle hx)) (fun P hP ↦ h P (hP.trans hle))
      (fun P hP ↦ pairs P (hP.trans hle))
    exact ⟨g, fun x ↦ (QuotientGroup.eq.mp (hg x)).1⟩
  have hc (M : OpenNormalSubgroup Γ) : IsClosed (S M) := by
    unfold S
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun x ↦ M.isClosed.preimage
      (show Continuous fun g : Γ ↦ (j x)⁻¹ * (g * i x * g⁻¹) by fun_prop)
  have : Nonempty (OpenNormalSubgroup Γ) := ⟨N⟩
  obtain ⟨g, hg⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    S hd hn (fun M ↦ (hc M).isCompact) hc
  refine ⟨g, fun x ↦ ?_⟩
  by_contra hx
  obtain ⟨M, hM⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    (isClosed_singleton (x := (j x)⁻¹ * (g * i x * g⁻¹))).isOpen_compl
    (show (1 : Γ) ≠ _ from fun he ↦ hx (inv_mul_eq_one.mp he.symm))
  exact hM (Set.mem_iInter.mp hg M x) rfl

end Nyll.NeukirchUchida.ArithmeticPlaces

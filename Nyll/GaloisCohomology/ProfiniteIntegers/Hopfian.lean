/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.GaloisCohomology.ProfiniteIntegers.CyclotomicTorsionQuotient
public import Nyll.ProCGroups.Topologies.ContinuousMulEquiv

/-! # Surjective endomorphisms of the profinite integers -/

public section

universe u

open Function Multiplicative

namespace ClassFormation

local notation "Z" => Multiplicative ZHat

/-- A continuous additive endomorphism of the profinite integers
is multiplication by its value at one. -/
theorem zHat_apply_eq_mul (f : Z →* Z) (hf : Continuous f) (x : Z) :
    (f x).toAdd = x.toAdd * (f (ofAdd 1)).toAdd := by
  have he : (fun a : ZHat ↦ (f (ofAdd a)).toAdd) =
      (fun a : ZHat ↦ a * (f (ofAdd 1)).toAdd) := by
    apply denseRange_intCast_zHat.equalizer
      (continuous_toAdd.comp (hf.comp continuous_ofAdd)) (continuous_id.mul continuous_const)
    funext n
    change (f (ofAdd (n : ZHat))).toAdd = (n : ZHat) * (f (ofAdd 1)).toAdd
    have hn : ofAdd (n : ZHat) = ofAdd (1 : ZHat) ^ n := by
      apply toAdd.injective
      rw [toAdd_zpow, toAdd_ofAdd, toAdd_ofAdd, zsmul_eq_mul, mul_one]
    rw [hn, map_zpow, toAdd_zpow, zsmul_eq_mul]
  exact congrFun he x.toAdd

/-- A continuous epimorphism of the profinite integers is injective. -/
theorem zHat_injective_of_surjective (f : Z →* Z) (hf : Continuous f)
    (hs : Surjective f) : Injective f := by
  obtain ⟨a, ha⟩ := hs (ofAdd 1)
  have he (x : Z) : (f x).toAdd * a.toAdd = x.toAdd := by
    rw [zHat_apply_eq_mul f hf, mul_assoc, mul_comm _ a.toAdd,
      ← zHat_apply_eq_mul f hf, ha, toAdd_ofAdd, mul_one]
  intro x y h
  exact toAdd.injective (by rw [← he x, ← he y, h])

/-- Two continuous surjections from a compact group to copies of
the profinite integers cannot have strictly nested kernels. -/
theorem ker_eq_of_zHat_ker_le {G : Type u} {Γ Δ : Type*}
    [Group G] [Group Γ] [Group Δ] [TopologicalSpace G] [TopologicalSpace Γ]
    [TopologicalSpace Δ] [CompactSpace G] [T2Space Γ]
    (i : Z ≃ₜ* Γ) (j : Z ≃ₜ* Δ) (p : G →* Γ) (q : G →* Δ)
    (hp : Surjective p) (hq : Surjective q) (hcp : Continuous p)
    (hcq : Continuous q) (h : p.ker ≤ q.ker) : p.ker = q.ker := by
  let r := p.liftOfSurjective hp ⟨q, h⟩
  have hr (x : G) : r (p x) = q x := p.liftOfRightInverse_comp_apply _ _ _ x
  have hc : Continuous r := (hcp.isClosedMap.isQuotientMap hcp hp).continuous_iff.mpr
    (hcq.congr fun x ↦ (hr x).symm)
  have hs : Surjective r := by
    intro y
    obtain ⟨x, rfl⟩ := hq y
    exact ⟨p x, hr x⟩
  let f := j.symm.toMulEquiv.toMonoidHom.comp (r.comp i.toMulEquiv.toMonoidHom)
  have hi : Injective f := zHat_injective_of_surjective f
    (j.symm.continuous_toFun.comp (hc.comp i.continuous_toFun))
    (j.symm.surjective.comp (hs.comp i.surjective))
  refine le_antisymm h fun x hx ↦ ?_
  apply i.symm.injective
  apply hi
  change j.symm (r (i (i.symm (p x)))) = j.symm (r (i (i.symm 1)))
  rw [i.apply_symm_apply, i.apply_symm_apply, hr, MonoidHom.mem_ker.mp hx, map_one r]

end ClassFormation

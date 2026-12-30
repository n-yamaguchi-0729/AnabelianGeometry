/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.PrimaryInertiaSpecializationTransfer
public import Nyll.ProCGroups.Abelian.AbelianProPKernel

/-! # Torsion-free inertia comparison from vanishing on the original kernel -/

@[expose] public section

noncomputable section

namespace AnabelianGeometry.WeightFiltration

universe u v w x g

section QuotientKernel

open ProCGroups.Abelian

/-- For a surjective geometric specialization, the original group elements
in its kernel detect the kernel of the induced p-adic abelian map. -/
theorem ker_mapLinear_le_of_original_kernel
    (p : ℕ) [Fact p.Prime] {G H : Type u}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [CompactSpace H] [T2Space H] [TotallyDisconnectedSpace H]
    {V : Type v} [AddCommGroup V] [Module ℤ_[p] V]
    (f : G →ₜ* H) (hf : Function.Surjective f)
    (a : Additive (AbelianProPQuotient p G) →ₗ[ℤ_[p]] V)
    (ha : ∀ z : G, f z = 1 → a (Additive.ofMul (AbelianProPQuotient.mk p G z)) = 0) :
    LinearMap.ker (AbelianProPQuotient.mapLinear p G f) ≤ LinearMap.ker a := by
  intro x hx
  have hx' : x.toMul ∈ (AbelianProPQuotient.map p f).toMonoidHom.ker :=
    congrArg Additive.toMul (LinearMap.mem_ker.mp hx)
  rw [AbelianProPQuotient.ker_map_of_surjective p f hf] at hx'
  obtain ⟨z, hz, hzx⟩ := hx'
  have he : Additive.ofMul (AbelianProPQuotient.mk p G z) = x :=
    congrArg Additive.ofMul hzx
  exact LinearMap.mem_ker.mpr ((congrArg a he).symm.trans (ha z hz))

end QuotientKernel

variable (p : ℕ) [Fact p.Prime]
  {I : Type g} [Monoid I]
  {A : Type u} {B : Type v} {C : Type w} {D : Type x}
  [AddCommGroup A] [AddCommGroup B] [AddCommGroup C] [AddCommGroup D]
  [Module ℤ_[p] A] [Module ℤ_[p] B] [Module ℤ_[p] C] [Module ℤ_[p] D]

/-- For the torsion-free inertia comparison, the finite-level statement
that specialization kills no additional Tate coordinates suffices. -/
theorem inertiaTorsionFreeDescent_bijective_of_reduction_kernel
    (ρ : Representation ℤ_[p] I A) (σ : Representation ℤ_[p] I C)
    [Module.IsTorsionFree ℤ_[p] B] [Module.IsTorsionFree ℤ_[p] D]
    (s : A →ₗ[ℤ_[p]] B) (hs : ∀ i, s.comp (ρ i) = s) (hs_surj : Function.Surjective s)
    (t : C →ₗ[ℤ_[p]] D) (ht : ∀ i, t.comp (σ i) = t)
    (a : A →ₗ[ℤ_[p]] C) (ha : ∀ i, a.comp (ρ i) = (σ i).comp a)
    (ha_surj : Function.Surjective a)
    (hker : LinearMap.ker a ≤ LinearMap.ker (inertiaTorsionFreeProjection p ρ))
    (hred : LinearMap.ker s ≤ LinearMap.ker (t.comp a))
    (ht_inj : Function.Injective (inertiaTorsionFreeDescent p σ t ht)) :
    Function.Bijective (inertiaTorsionFreeDescent p ρ s hs) := by
  let qA := inertiaTorsionFreeProjection p ρ
  let qC := inertiaTorsionFreeProjection p σ
  let target := ρ.Coinvariants ⧸ Submodule.torsion ℤ_[p] ρ.Coinvariants
  let d : C →ₗ[ℤ_[p]] target := a.liftOfSurjective ha_surj ⟨qA, hker⟩
  have hd (z : A) : d (a z) = qA z := LinearMap.equivOfSurjective_apply ha_surj hker
  have hd_inv (i : I) : d.comp (σ i) = d := by
    apply LinearMap.ext
    intro z
    obtain ⟨w, rfl⟩ := ha_surj z
    change d (σ i (a w)) = d (a w)
    have hw : a (ρ i w) = σ i (a w) := LinearMap.congr_fun (ha i) w
    rw [← hw, hd, hd]
    exact congrArg (Submodule.mkQ (Submodule.torsion ℤ_[p] ρ.Coinvariants))
      (Representation.Coinvariants.mk_self_apply ρ i w)
  let e := inertiaTorsionFreeDescent p σ d hd_inv
  have he (z : A) : e (qC (a z)) = qA z := by
    change inertiaTorsionFreeDescent p σ d hd_inv (inertiaTorsionFreeProjection p σ (a z)) = _
    rw [inertiaTorsionFreeDescent_projection, hd]
  let S := inertiaTorsionFreeDescent p ρ s hs
  change Function.Bijective S
  refine ⟨LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr ?_), ?_⟩
  · intro y hy
    obtain ⟨z, rfl⟩ := inertiaTorsionFreeProjection_surjective p ρ y
    have hsz : s z = 0 :=
      (inertiaTorsionFreeDescent_projection p ρ s hs z).symm.trans hy
    have htz : t (a z) = 0 := LinearMap.mem_ker.mp (hred (LinearMap.mem_ker.mpr hsz))
    have hq : qC (a z) = 0 := by
      apply ht_inj
      exact (inertiaTorsionFreeDescent_projection p σ t ht (a z)).trans
        (htz.trans ((inertiaTorsionFreeDescent p σ t ht).map_zero).symm)
    exact (he z).symm.trans ((congrArg e hq).trans e.map_zero)
  · intro b
    obtain ⟨z, rfl⟩ := hs_surj b
    exact ⟨qA z, inertiaTorsionFreeDescent_projection p ρ s hs z⟩

end AnabelianGeometry.WeightFiltration

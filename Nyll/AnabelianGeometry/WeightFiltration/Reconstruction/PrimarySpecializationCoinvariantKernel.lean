/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.PrimaryInertiaSpecializationTransfer
public import Nyll.ProCGroups.Abelian.PrimaryBoundaryRelations

/-! # The actual torsion-free coinvariant isomorphism from specialization kernels -/

public section

noncomputable section

open ProCGroups ProCGroups.Abelian ProCGroups.ProC

namespace AnabelianGeometry.WeightFiltration

universe u v g

/-- A surjective specialization with the torsion-free inertia kernel
literally induces the corresponding linear isomorphism. Invariance follows
from the proved equality of the kernels. -/
theorem exists_inertiaTorsionFreeLinearEquiv_of_specializationKernel
    (p : ℕ) [Fact p.Prime] {I : Type g} [Monoid I]
    {A : Type u} {B : Type v} [AddCommGroup A] [AddCommGroup B]
    [Module ℤ_[p] A] [Module ℤ_[p] B] [Module.IsTorsionFree ℤ_[p] B]
    (ρ : Representation ℤ_[p] I A) (s : A →ₗ[ℤ_[p]] B)
    (hs : Function.Surjective s)
    (h : ∀ a, s a = 0 ↔ inertiaTorsionFreeProjection p ρ a = 0) :
    ∃ e : (ρ.Coinvariants ⧸ Submodule.torsion ℤ_[p] ρ.Coinvariants) ≃ₗ[ℤ_[p]] B,
      ∀ a, e (inertiaTorsionFreeProjection p ρ a) = s a := by
  let q := inertiaTorsionFreeProjection p ρ
  have hInv (i : I) : s.comp (ρ i) = s := by
    apply LinearMap.ext
    intro a
    change s (ρ i a) = s a
    apply sub_eq_zero.mp
    rw [← map_sub]
    apply (h (ρ i a - a)).mpr
    rw [map_sub]
    apply sub_eq_zero.mpr
    exact congrArg (Submodule.mkQ (Submodule.torsion ℤ_[p] ρ.Coinvariants))
      (Representation.Coinvariants.mk_self_apply ρ i a)
  let d := inertiaTorsionFreeDescent p ρ s hInv
  have hBij : Function.Bijective d := by
    refine ⟨LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr ?_), ?_⟩
    · intro a ha
      obtain ⟨v, rfl⟩ := inertiaTorsionFreeProjection_surjective p ρ a
      exact (h v).mp ((inertiaTorsionFreeDescent_projection p ρ s hInv v).symm.trans ha)
    · intro b
      obtain ⟨v, rfl⟩ := hs b
      exact ⟨q v, inertiaTorsionFreeDescent_projection p ρ s hInv v⟩
  exact ⟨LinearEquiv.ofBijective d hBij, inertiaTorsionFreeDescent_projection p ρ s hInv⟩

/-- The primary quotient of the actual abelian specialization satisfies the
linear isomorphism as soon as its representative kernel has been proved. -/
theorem exists_primarySpecializationCoinvariantEquiv_of_representativeKernel
    (p : ℕ) [Fact p.Prime] {I : Type g} [Monoid I] {G H T : Type u}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [T2Space G] [TotallyDisconnectedSpace G]
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H]
    [T2Space H] [TotallyDisconnectedSpace H]
    [Group T] [TopologicalSpace T] [IsTopologicalGroup T] [CompactSpace T]
    [T2Space T] [TotallyDisconnectedSpace T]
    [Module.IsTorsionFree ℤ_[p] (Additive (AbelianProPQuotient p H))]
    (f : TopologicalAbelianization G →ₜ* TopologicalAbelianization H)
    (hf : Function.Surjective f) (d : AbelianProPQuotient p G ≃ₜ* AbelianProPQuotient p T)
    (ρ : Representation ℤ_[p] I (Additive (AbelianProPQuotient p T))) :
    let _ : TotallyDisconnectedSpace (TopologicalAbelianization H) :=
      totallyDisconnectedSpace_quotient_closedNormal (Subgroup.closedCommutator H)
        (Subgroup.isClosed_closedCommutator H)
    (∀ a : G, primaryQuotientMap p f (AbelianProPQuotient.mk p G a) = 1 ↔
      inertiaTorsionFreeProjection p ρ (Additive.ofMul (d (AbelianProPQuotient.mk p G a))) = 0) →
    ∃ e : (ρ.Coinvariants ⧸ Submodule.torsion ℤ_[p] ρ.Coinvariants) ≃ₗ[ℤ_[p]]
      Additive (AbelianProPQuotient p H),
      ∀ a : G, e (inertiaTorsionFreeProjection p ρ
        (Additive.ofMul (d (AbelianProPQuotient.mk p G a)))) =
        Additive.ofMul (primaryQuotientMap p f (AbelianProPQuotient.mk p G a)) := by
  intro hDisc h
  let : TotallyDisconnectedSpace (TopologicalAbelianization H) := hDisc
  let d₀ := ContinuousMonoidHom.ofClass d.symm
  let σ := (primaryQuotientMap p f).comp d₀
  let s := continuousHom_padicLinearMap p (AbelianProPQuotient.hasOpenNormalBasisInClass p T)
    (AbelianProPQuotient.hasOpenNormalBasisInClass p H) σ
  have hVal (a : G) : s (Additive.ofMul (d (AbelianProPQuotient.mk p G a))) =
      Additive.ofMul (primaryQuotientMap p f (AbelianProPQuotient.mk p G a)) := by
    change Additive.ofMul (primaryQuotientMap p f (d.symm (d (AbelianProPQuotient.mk p G a)))) = _
    rw [d.symm_apply_apply]
  have hs : Function.Surjective s := by
    intro b
    obtain ⟨b₀, hb₀⟩ := QuotientGroup.mk'_surjective
      (proCResidualCore (FiniteGroupClass.pGroup p) (TopologicalAbelianization H)) b.toMul
    obtain ⟨a₀, rfl⟩ := hf b₀
    obtain ⟨a, ha⟩ := TopologicalAbelianization.surjective_mk G a₀
    refine ⟨Additive.ofMul (d (AbelianProPQuotient.mk p G a)), ?_⟩
    rw [hVal]
    apply Additive.toMul.injective
    change primaryQuotientMap p f (QuotientGroup.mk' _ (TopologicalAbelianization.mk G a)) = b.toMul
    rw [primaryQuotientMap_apply_mk, ha]
    exact hb₀
  have hKer (a : Additive (AbelianProPQuotient p T)) :
      s a = 0 ↔ inertiaTorsionFreeProjection p ρ a = 0 := by
    obtain ⟨v, hv⟩ := (d.surjective.comp (AbelianProPQuotient.surjective_mk p G)) a.toMul
    have ha : Additive.ofMul (d (AbelianProPQuotient.mk p G v)) = a := congrArg Additive.ofMul hv
    rw [← ha, hVal]
    exact (Additive.ofMul.injective.eq_iff).trans (h v)
  obtain ⟨e, he⟩ := exists_inertiaTorsionFreeLinearEquiv_of_specializationKernel p ρ s hs hKer
  exact ⟨e, fun a => (he (Additive.ofMul (d (AbelianProPQuotient.mk p G a)))).trans (hVal a)⟩

end AnabelianGeometry.WeightFiltration

module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AnabelianGeometry.CuspidalInertia.CyclotomicType
public import Nyll.EtaleFundamentalGroups.GeometricFiber.ArithmeticKernelEquivalence

/-! # Transport of the intrinsic inertia conditions

The group-theoretic functoriality used in Corollary 5.5 of Naganori Yamaguchi,
*Metabelian geometry over hyperbolic curves*.
-/

@[expose] public section

open ProCGroups ProCGroups.Completion ProCGroups.ProC

namespace AnabelianGeometry.CuspidalInertia

/-- Normal terminality is invariant under transport by a group isomorphism. -/
theorem isNormallyTerminal_map_iff
    {G H : Type*} [Group G] [Group H] (e : G ≃* H) (I : Subgroup G) :
    IsNormallyTerminal (I.map e.toMonoidHom) ↔ IsNormallyTerminal I := by
  unfold IsNormallyTerminal
  rw [← Subgroup.map_equiv_normalizer_eq]
  exact (Subgroup.map_injective e.injective).eq_iff

universe u

variable {k κ : Type*} [Field k] [Field κ] [Algebra k κ]
variable [TopologicalSpace Gal(κ/k)]
variable {E₁ E₂ : Type u} [Group E₁] [Group E₂]
variable [TopologicalSpace E₁] [IsTopologicalGroup E₁] [T2Space E₁]
variable [TopologicalSpace E₂] [IsTopologicalGroup E₂] [T2Space E₂]
variable (p : ℕ) [Fact p.Prime] (q₁ : E₁ →ₜ* Gal(κ/k)) (q₂ : E₂ →ₜ* Gal(κ/k))
variable [CompactSpace q₁.toMonoidHom.ker] [TotallyDisconnectedSpace q₁.toMonoidHom.ker]
variable [CompactSpace q₂.toMonoidHom.ker] [TotallyDisconnectedSpace q₂.toMonoidHom.ker]

/-- A continuous arithmetic isomorphism over the original Galois group
transports the full open-normalizer and cyclotomic action conditions. -/
theorem isCyclotomicType_map_iff
    (hP₁ : HasOpenNormalBasisInClass (FiniteGroupClass.pGroup p) q₁.toMonoidHom.ker)
    (hP₂ : HasOpenNormalBasisInClass (FiniteGroupClass.pGroup p) q₂.toMonoidHom.ker)
    (e : E₁ ≃ₜ* E₂) (he : ∀ g, q₂ (e g) = q₁ g)
    (I₁ : ClosedSubgroup q₁.toMonoidHom.ker) :
    let d := kernelContinuousMulEquiv e q₁.toMonoidHom q₂.toMonoidHom he
    let I₂ : ClosedSubgroup q₂.toMonoidHom.ker :=
      ⟨(I₁ : Subgroup q₁.toMonoidHom.ker).map d.toMonoidHom,
        (I₁.isClosed'.isCompact.image d.continuous).isClosed⟩
    IsCyclotomicType p q₂ hP₂ I₂ ↔ IsCyclotomicType p q₁ hP₁ I₁ := by
  intro d I₂
  let J₁ := (I₁ : Subgroup q₁.toMonoidHom.ker).map q₁.toMonoidHom.ker.subtype
  let J₂ := (I₂ : Subgroup q₂.toMonoidHom.ker).map q₂.toMonoidHom.ker.subtype
  let N₁ := Subgroup.normalizer (J₁ : Set E₁)
  let N₂ := Subgroup.normalizer (J₂ : Set E₂)
  have hJ : J₁.map e.toMonoidHom = J₂ := by
    change ((I₁ : Subgroup q₁.toMonoidHom.ker).map q₁.toMonoidHom.ker.subtype).map
      e.toMonoidHom =
        ((I₁ : Subgroup q₁.toMonoidHom.ker).map d.toMonoidHom).map q₂.toMonoidHom.ker.subtype
    rw [Subgroup.map_map, Subgroup.map_map]
    rfl
  have hN : N₁.map e.toMonoidHom = N₂ := by
    change (Subgroup.normalizer (J₁ : Set E₁)).map e.toMonoidHom =
      Subgroup.normalizer (J₂ : Set E₂)
    rw [Subgroup.map_equiv_normalizer_eq J₁ e.toMulEquiv, hJ]
  have hq : q₂.toMonoidHom.comp e.toMonoidHom = q₁.toMonoidHom := MonoidHom.ext he
  have hlabels : N₂.map q₂.toMonoidHom = N₁.map q₁.toMonoidHom := by
    rw [← hN, Subgroup.map_map, hq]
  have hpower (g : E₁) (z : q₁.toMonoidHom.ker) :
      e (padicPowerHom p hP₁ z (Multiplicative.ofAdd
        (cyclotomicCharacter κ p (q₁ g).toRingEquiv : ℤ_[p])) : E₁) =
      (padicPowerHom p hP₂ (d z) (Multiplicative.ofAdd
        (cyclotomicCharacter κ p (q₂ (e g)).toRingEquiv : ℤ_[p])) : E₂) := by
    have h := map_padicPowerHom p hP₁ hP₂ (ContinuousMonoidHom.ofClass d) z
      (cyclotomicCharacter κ p (q₁ g).toRingEquiv : ℤ_[p])
    rw [he]
    exact congrArg Subtype.val h
  constructor
  · rintro ⟨hopen, hact⟩
    refine ⟨?_, ?_⟩
    · change IsOpen (N₁.map q₁.toMonoidHom : Set Gal(κ/k))
      rw [← hlabels]
      exact hopen
    · intro γ hγ z hz
      have hn : e γ ∈ N₂ := hN ▸ (show e γ ∈ N₁.map e.toMonoidHom from ⟨γ, hγ, rfl⟩)
      have hd : d z ∈ I₂ := ⟨z, hz, rfl⟩
      apply e.injective
      rw [map_mul, map_mul, map_inv, hpower]
      exact hact (e γ) hn (d z) hd
  · rintro ⟨hopen, hact⟩
    refine ⟨?_, ?_⟩
    · change IsOpen (N₂.map q₂.toMonoidHom : Set Gal(κ/k))
      rw [hlabels]
      exact hopen
    · intro γ hγ z hz
      have hn : γ ∈ N₁.map e.toMonoidHom := hN.symm ▸ hγ
      obtain ⟨g, hg, rfl⟩ := hn
      obtain ⟨x, hx, rfl⟩ := hz
      have h := congrArg e (hact g hg x hx)
      rw [map_mul, map_mul, map_inv, hpower] at h
      exact h

end AnabelianGeometry.CuspidalInertia

namespace AnabelianGeometry.CuspidalInertia

open ProCGroups ProCGroups.ProC

/-- Geometric conjugation preserves both recognition conditions on closed
subgroups of the arithmetic kernel. -/
theorem cyclotomic_terminal_conj_iff
    {k κ E : Type*} [Field k] [Field κ] [Algebra k κ] [TopologicalSpace Gal(κ/k)]
    [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [T2Space E]
    (p : ℕ) [Fact p.Prime] (π : E →ₜ* Gal(κ/k))
    [CompactSpace π.toMonoidHom.ker] [TotallyDisconnectedSpace π.toMonoidHom.ker]
    (hP : HasOpenNormalBasisInClass (FiniteGroupClass.pGroup p) π.toMonoidHom.ker)
    (I : ClosedSubgroup π.toMonoidHom.ker) (g : π.toMonoidHom.ker) :
    let J : ClosedSubgroup π.toMonoidHom.ker :=
      ⟨I.toSubgroup.map (MulAut.conj g).toMonoidHom,
        (I.isClosed'.isCompact.image
          (continuous_const.mul continuous_id |>.mul continuous_const)).isClosed⟩
    (IsCyclotomicType p π hP J ∧ IsNormallyTerminal J.toSubgroup) ↔
      (IsCyclotomicType p π hP I ∧ IsNormallyTerminal I.toSubgroup) := by
  intro J
  let F : E ≃ₜ* E :=
    { toMulEquiv := MulAut.conj (g : E)
      continuous_toFun := (continuous_const.mul continuous_id).mul continuous_const
      continuous_invFun := (continuous_const.mul continuous_id).mul continuous_const }
  have hF (x : E) : π (F x) = π x := by
    have hg : π (g : E) = 1 := g.property
    change π ((g : E) * x * (g : E)⁻¹) = π x
    rw [map_mul, map_mul, map_inv, hg, one_mul, inv_one, mul_one]
  let FK := kernelContinuousMulEquiv F π.toMonoidHom π.toMonoidHom hF
  have hFK : FK.toMonoidHom = (MulAut.conj g).toMonoidHom := by
    ext z
    rfl
  have hc := isCyclotomicType_map_iff p π π hP hP F hF I
  let J' : ClosedSubgroup π.toMonoidHom.ker :=
    ⟨I.toSubgroup.map FK.toMonoidHom, (I.isClosed'.isCompact.image FK.continuous).isClosed⟩
  have hJ : J' = J := by
    have h : J'.toSubgroup = J.toSubgroup := by
      change I.toSubgroup.map FK.toMonoidHom = I.toSubgroup.map (MulAut.conj g).toMonoidHom
      rw [hFK]
    apply ClosedSubgroup.ext
    exact congrArg (fun H : Subgroup π.toMonoidHom.ker => (H : Set π.toMonoidHom.ker)) h
  change IsCyclotomicType p π hP J' ↔ IsCyclotomicType p π hP I at hc
  rw [hJ] at hc
  exact and_congr hc (isNormallyTerminal_map_iff (MulAut.conj g) I.toSubgroup)

/-- Recognition applies to a geometric conjugate of one marked inertia
subgroup under the continuous identification of the arithmetic kernel. -/
theorem cyclotomic_terminal_of_geometric_conj
    {k κ E G : Type*} [Field k] [Field κ] [Algebra k κ] [TopologicalSpace Gal(κ/k)]
    [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [T2Space E]
    [Group G] [TopologicalSpace G]
    (p : ℕ) [Fact p.Prime] (π : E →ₜ* Gal(κ/k))
    [CompactSpace π.toMonoidHom.ker] [TotallyDisconnectedSpace π.toMonoidHom.ker]
    (hP : HasOpenNormalBasisInClass (FiniteGroupClass.pGroup p) π.toMonoidHom.ker)
    (e : G ≃ₜ* π.toMonoidHom.ker) (J : Subgroup G)
    (L I : ClosedSubgroup π.toMonoidHom.ker)
    (hL : L.toSubgroup = J.map e.toMonoidHom) (g : G)
    (hI : I.toSubgroup = (J.map (MulAut.conj g).toMonoidHom).map e.toMonoidHom)
    (h : IsCyclotomicType p π hP L ∧ IsNormallyTerminal L.toSubgroup) :
    IsCyclotomicType p π hP I ∧ IsNormallyTerminal I.toSubgroup := by
  let N : ClosedSubgroup π.toMonoidHom.ker :=
    ⟨L.toSubgroup.map (MulAut.conj (e g)).toMonoidHom,
      (L.isClosed'.isCompact.image
        ((continuous_const.mul continuous_id).mul continuous_const)).isClosed⟩
  have hcomp : e.toMonoidHom.comp (MulAut.conj g).toMonoidHom =
      (MulAut.conj (e g)).toMonoidHom.comp e.toMonoidHom := by
    apply MonoidHom.ext
    intro a
    change e (g * a * g⁻¹) = e g * e a * (e g)⁻¹
    rw [map_mul, map_mul, map_inv]
  have hIN : I.toSubgroup = N.toSubgroup := by
    change I.toSubgroup = L.toSubgroup.map (MulAut.conj (e g)).toMonoidHom
    rw [hI, hL, Subgroup.map_map, Subgroup.map_map, hcomp]
  have hIN' : I = N := ClosedSubgroup.ext
    (congrArg (fun H : Subgroup π.toMonoidHom.ker => (H : Set π.toMonoidHom.ker)) hIN)
  rw [hIN']
  exact (cyclotomic_terminal_conj_iff p π hP L (e g)).mpr h

end AnabelianGeometry.CuspidalInertia

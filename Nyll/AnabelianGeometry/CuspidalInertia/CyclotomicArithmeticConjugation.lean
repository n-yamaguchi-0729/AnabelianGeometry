/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.CuspidalInertia.CyclotomicType
public import Nyll.ProCGroups.Topologies.Conjugation

/-! # Cyclotomic recognition under arithmetic conjugation -/

@[expose] public section

noncomputable section

open ProCGroups ProCGroups.ProC ProCGroups.Completion

namespace AnabelianGeometry.CuspidalInertia

/-- Arithmetic conjugation preserves cyclotomic type. It conjugates the
open Galois image and leaves the value of the cyclotomic character fixed. -/
theorem isCyclotomicType_arithmetic_conj
    {k κ E : Type*} [Field k] [Field κ] [Algebra k κ]
    [TopologicalSpace Gal(κ/k)] [IsTopologicalGroup Gal(κ/k)]
    [Group E] [TopologicalSpace E] [T2Space E] [IsTopologicalGroup E]
    (p : ℕ) [Fact p.Prime] (π : E →ₜ* Gal(κ/k))
    [CompactSpace π.toMonoidHom.ker] [TotallyDisconnectedSpace π.toMonoidHom.ker]
    (hP : HasOpenNormalBasisInClass (FiniteGroupClass.pGroup p) π.toMonoidHom.ker)
    (I : ClosedSubgroup π.toMonoidHom.ker) (hI : IsCyclotomicType p π hP I) (a : E) :
    let e := ProCGroups.Subgroup.conjNormalContinuousMulEquiv π.toMonoidHom.ker a
    let J : ClosedSubgroup π.toMonoidHom.ker :=
      ⟨I.toSubgroup.map e.toMonoidHom, (I.isClosed'.isCompact.image e.continuous).isClosed⟩
    IsCyclotomicType p π hP J := by
  intro e J
  let G := π.toMonoidHom.ker
  let f := MulAut.conj a
  let b := MulAut.conj (π a)
  let M := I.toSubgroup.map G.subtype
  let L := J.toSubgroup.map G.subtype
  let N := Subgroup.normalizer (M : Set E)
  let N' := Subgroup.normalizer (L : Set E)
  have hM : M.map f.toMonoidHom = L := by
    change (I.toSubgroup.map G.subtype).map f.toMonoidHom =
      (I.toSubgroup.map e.toMonoidHom).map G.subtype
    rw [Subgroup.map_map, Subgroup.map_map]
    rfl
  have hN : N.map f.toMonoidHom = N' := by
    change (Subgroup.normalizer (M : Set E)).map f.toMonoidHom = Subgroup.normalizer (L : Set E)
    rw [Subgroup.map_equiv_normalizer_eq, hM]
  have hπ : π.toMonoidHom.comp f.toMonoidHom = b.toMonoidHom.comp π.toMonoidHom := by
    apply MonoidHom.ext
    intro γ
    change π (a * γ * a⁻¹) = π a * π γ * (π a)⁻¹
    simp only [map_mul, map_inv]
  have himage : N'.map π.toMonoidHom = (N.map π.toMonoidHom).map b.toMonoidHom := by
    rw [← hN, Subgroup.map_map, hπ, ← Subgroup.map_map]
  let χ : Gal(κ/k) →* ℤ_[p]ˣ :=
    { toFun := fun σ => cyclotomicCharacter κ p σ.toRingEquiv
      map_one' := (cyclotomicCharacter κ p).map_one
      map_mul' := fun σ τ => (cyclotomicCharacter κ p).map_mul σ.toRingEquiv τ.toRingEquiv }
  have hχ (γ : E) : χ (π (f γ)) = χ (π γ) := by
    have h := DFunLike.congr_fun hπ γ
    change π (f γ) = b (π γ) at h
    rw [h]
    change χ (π a * π γ * (π a)⁻¹) = χ (π γ)
    rw [map_mul, map_mul, map_inv, mul_inv_cancel_comm]
  refine ⟨?_, ?_⟩
  · change IsOpen (N'.map π.toMonoidHom : Set Gal(κ/k))
    rw [himage, Subgroup.coe_map]
    let B : Gal(κ/k) ≃ₜ Gal(κ/k) :=
      { toEquiv := b.toEquiv
        continuous_toFun := (continuous_const.mul continuous_id).mul continuous_const
        continuous_invFun := (continuous_const.mul continuous_id).mul continuous_const }
    exact B.isOpenMap _ hI.1
  · intro δ hδ z hz
    have hδ' : δ ∈ N.map f.toMonoidHom := hN.symm ▸ hδ
    obtain ⟨γ, hγ, rfl⟩ := hδ'
    obtain ⟨x, hx, rfl⟩ := hz
    have hpow := map_padicPowerHom p hP hP
      (ContinuousMonoidHom.toContinuousMonoidHom e) x (χ (π γ) : ℤ_[p])
    have h := congrArg f (hI.2 γ hγ x hx)
    rw [map_mul, map_mul, map_inv] at h
    change f γ * (e x : E) * (f γ)⁻¹ =
      (e (padicPowerHom p hP x (Multiplicative.ofAdd (χ (π γ) : ℤ_[p]))) : E) at h
    change f γ * (e x : E) * (f γ)⁻¹ =
      (padicPowerHom p hP (e x) (Multiplicative.ofAdd (χ (π (f γ)) : ℤ_[p])) : E)
    rw [hχ]
    exact h.trans (congrArg Subtype.val hpow)

end AnabelianGeometry.CuspidalInertia

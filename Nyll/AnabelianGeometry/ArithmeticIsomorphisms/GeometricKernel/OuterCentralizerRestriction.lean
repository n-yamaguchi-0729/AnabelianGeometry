/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.GeometricKernel.OuterCentralizerExtension
public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.MarkedQuotients.MarkedModelPreimageTransport

/-! # Extending a geometric automorphism over an open arithmetic preimage -/

@[expose] public section

noncomputable section

open ProCGroups

namespace AnabelianGeometry.ArithmeticIsomorphisms

variable {P Γ V Δ : Type*}
  [Group P] [TopologicalSpace P]
  [Group Γ] [TopologicalSpace Γ]
  [Group V] [TopologicalSpace V]
  [Group Δ] [TopologicalSpace Δ]
  (π : P →ₜ* Γ) (H : OpenSubgroup Γ) (σ : V →ₜ* Δ)
  (r : Δ →* Γ) (hr : Function.Injective r)
  (S : MarkedModelPreimage π σ.toMonoidHom H.toSubgroup r)

local notation "D" => MonoidHom.ker (ContinuousMonoidHom.toMonoidHom π)
local notation "D'" => MonoidHom.ker (ContinuousMonoidHom.toMonoidHom σ)

variable [IsTopologicalGroup V] [CompactSpace V] [T2Space V] [T2Space Δ]

/-- A continuous geometric automorphism commuting with the outer action of H
extends over any actual arithmetic model of the preimage of H. -/
theorem existsUnique_overQuotientEquiv_of_centralizes_open_outer_action
    (hσ : Function.Surjective σ)
    (hcenter : Subgroup.center D = ⊥) (e : D ≃ₜ* D)
    (he : ∀ g : P, π g ∈ H → Commute
      (MulAut.toOuter D e.toMulEquiv)
      (MulAut.toOuter D (MulAut.conjNormal g : MulAut D))) :
    let K := S.geometricKernelEquiv π σ.toMonoidHom H.toSubgroup r hr
    let a := (K.trans e).trans K.symm
    ∃! E : OverQuotientEquiv σ.toMonoidHom σ.toMonoidHom,
      ∀ x : D', E.val x = (a x : V) := by
  intro K a
  have hc : Subgroup.center D' = ⊥ := by
    rw [← Subgroup.map_center_eq K.symm, hcenter, Subgroup.map_bot]
  apply existsUnique_overQuotientEquiv_of_centralizes_outer_action σ hσ hc a
  intro v
  let b := S.equiv v
  have h := he b.val b.property
  obtain ⟨z, hz⟩ := (MulAut.commute_toOuter_iff _ _).mp h
  apply (MulAut.commute_toOuter_iff _ _).mpr
  refine ⟨K.symm z, fun x => K.injective ?_⟩
  have hK (x : D') : K (MulAut.conjNormal v x) = MulAut.conjNormal b.val (K x) := by
    apply Subtype.ext
    change (S.equiv (v * x.val * v⁻¹)).val = b.val * (S.equiv x.val).val * b.val⁻¹
    rw [map_mul, map_mul, map_inv]
    rfl
  rw [map_mul, map_mul, map_inv, K.apply_symm_apply, hK]
  have hKe (x : D') : K (a x) = e (K x) := K.apply_symm_apply _
  change K (a (MulAut.conjNormal v x)) = z *
    MulAut.conjNormal b.val (K (a x)) * z⁻¹
  rw [hKe, hK, hKe]
  exact hz (K x)

omit [IsTopologicalGroup V] [CompactSpace V] [T2Space V] [T2Space Δ] in
/-- A geometrically inner arithmetic extension has geometrically inner
restriction on the original kernel, via the same preimage comparison. -/
theorem mem_innerSubgroup_of_arithmetic_extension_eq_refl
    (d : D ≃ₜ* D) (L : OverQuotientEquiv σ.toMonoidHom σ.toMonoidHom)
    (hL : ∀ x : D', L.val x =
      (((S.geometricKernelEquiv π σ.toMonoidHom H.toSubgroup r hr).trans d).trans
        (S.geometricKernelEquiv π σ.toMonoidHom H.toSubgroup r hr).symm x : V))
    (hrefl : OuterEquiv.refl σ.toMonoidHom = OuterEquiv.mk L) :
    d.toMulEquiv ∈ MulAut.innerSubgroup D := by
  let K := S.geometricKernelEquiv π σ.toMonoidHom H.toSubgroup r hr
  obtain ⟨t, ht, hLt⟩ := (OuterEquiv.mk_eq_mk_iff _ _).mp hrefl
  let a : D' := ⟨t, ht⟩
  refine ⟨K a, ?_⟩
  apply MulEquiv.ext
  intro w
  let v := K.symm w
  have hv : K v = w := K.apply_symm_apply w
  have h : ((K.trans d).trans K.symm) v = a * v * a⁻¹ := by
    apply Subtype.ext
    exact (hL v).symm.trans (hLt v.val)
  have h' := congrArg K h
  change K (K.symm (d (K v))) = K (a * v * a⁻¹) at h'
  rw [K.apply_symm_apply, map_mul, map_mul, map_inv, hv] at h'
  exact h'.symm

end AnabelianGeometry.ArithmeticIsomorphisms

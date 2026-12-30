/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.GeometricFiber.ArithmeticKernelEquivalence
public import Nyll.ProCGroups.Topologies.QuotientMaps

/-!
# Restriction of the original marked arithmetic map

A subgroup of the retained Galois group determines literal preimages in the two original
arithmetic groups. The marked equivalence restricts to these preimages and retains every
original representative and label. The geometric kernel is unchanged by this restriction. In
particular no lift of a metabelian equivalence to the full fundamental groups is introduced.
-/

@[expose] public section

namespace ProCGroups

universe u v w

/-- Restrict the same marked arithmetic equivalence to the literal preimage
of any subgroup of its retained Galois group. -/
def markedArithmeticPreimageEquiv
    {P : Type u} {Q : Type v} {Γ : Type w}
    [Group P] [TopologicalSpace P] [Group Q] [TopologicalSpace Q] [Group Γ]
    (e : P ≃ₜ* Q) (qP : P →* Γ) (qQ : Q →* Γ)
    (he : ∀ x, qQ (e x) = qP x) (H : Subgroup Γ) :
    H.comap qP ≃ₜ* H.comap qQ where
  toMulEquiv :=
    { toFun := fun x => ⟨e x.val, by
        change qQ (e x.val) ∈ H
        exact (he x.val).symm ▸ x.property⟩
      invFun := fun y => ⟨e.symm y.val, by
        change qP (e.symm y.val) ∈ H
        exact ((he (e.symm y.val)).symm.trans
          (congrArg qQ (e.apply_symm_apply y.val))).symm ▸ y.property⟩
      left_inv := fun x => Subtype.ext (e.symm_apply_apply x.val)
      right_inv := fun y => Subtype.ext (e.apply_symm_apply y.val)
      map_mul' := fun x y => Subtype.ext (e.map_mul x.val y.val) }
  continuous_toFun := (e.continuous_toFun.comp continuous_subtypeVal).subtype_mk _
  continuous_invFun := (e.symm.continuous_toFun.comp continuous_subtypeVal).subtype_mk _

/-- Restriction changes only the carrier, not the specified arithmetic map. -/
theorem markedArithmeticPreimageEquiv_coe_apply
    {P : Type u} {Q : Type v} {Γ : Type w}
    [Group P] [TopologicalSpace P] [Group Q] [TopologicalSpace Q] [Group Γ]
    (e : P ≃ₜ* Q) (qP : P →* Γ) (qQ : Q →* Γ)
    (he : ∀ x, qQ (e x) = qP x) (H : Subgroup Γ) (x : H.comap qP) :
    (markedArithmeticPreimageEquiv e qP qQ he H x : Q) = e x.val := rfl

/-- The restricted marked map still has exactly the original Galois label. -/
theorem markedArithmeticPreimageEquiv_over_base
    {P : Type u} {Q : Type v} {Γ : Type w}
    [Group P] [TopologicalSpace P] [Group Q] [TopologicalSpace Q] [Group Γ]
    (e : P ≃ₜ* Q) (qP : P →* Γ) (qQ : Q →* Γ)
    (he : ∀ x, qQ (e x) = qP x) (H : Subgroup Γ) (x : H.comap qP) :
    qQ (markedArithmeticPreimageEquiv e qP qQ he H x) = qP x.val := he x.val

/-- Passing to a preimage of a Galois subgroup leaves the actual geometric
kernel unchanged, including its topology and original representatives. -/
def arithmeticPreimageKernelEquiv
    {P : Type u} {Γ : Type v}
    [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
    [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
    (q : P →ₜ* Γ) (H : Subgroup Γ) :
    q.toMonoidHom.ker ≃ₜ* (ContinuousMonoidHom.restrictPreimage q H).toMonoidHom.ker where
  toMulEquiv :=
    { toFun := fun d => ⟨⟨d.val, by
        change q d.val ∈ H
        exact (show q d.val = 1 from d.property).symm ▸ H.one_mem⟩,
        Subtype.ext d.property⟩
      invFun := fun d => ⟨d.val.val, congrArg Subtype.val d.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl }
  continuous_toFun := (continuous_subtypeVal.subtype_mk _).subtype_mk _
  continuous_invFun := (continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk _

/-- The unchanged geometric kernel is identified by the same ambient element. -/
theorem arithmeticPreimageKernelEquiv_coe_apply
    {P : Type u} {Γ : Type v}
    [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
    [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
    (q : P →ₜ* Γ) (H : Subgroup Γ) (d : q.toMonoidHom.ker) :
    ((arithmeticPreimageKernelEquiv q H d).val : P) = d.val := rfl

end ProCGroups

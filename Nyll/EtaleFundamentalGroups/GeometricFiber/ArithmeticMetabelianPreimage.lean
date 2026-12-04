/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.GeometricFiber.GeometricQuotientPreimage
public import Nyll.ProCGroups.Abelian.ArithmeticMetabelianMixedQuotient

/-!
# Arithmetic metabelianization under restriction of the base

Restriction to the original inverse image of a subgroup of the arithmetic base does not
change the geometric kernel or its second closed derived subgroup. Thus its metabelian
quotient is the actual inverse image inside the original arithmetic metabelian quotient,
with unchanged base labels.
-/

@[expose] public section

noncomputable section

namespace ProCGroups.Abelian.MixedAbelianProSigma

open FiniteStepSolvableQuotients

universe u v

variable {P : Type u} {Γ : Type v}
  [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
  [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]

/-- The original second geometric derived subgroup is unchanged inside
the arithmetic preimage. No metabelian comparison is an input. -/
theorem arithmeticSecondDerived_preimage
    (q : P →ₜ* Γ) (H : Subgroup Γ) :
    arithmeticSecondDerived (ContinuousMonoidHom.restrictPreimage q H).toMonoidHom.ker =
      (arithmeticSecondDerived q.toMonoidHom.ker).subgroupOf (H.comap q.toMonoidHom) := by
  let e := arithmeticPreimageKernelEquiv q H
  let f := ContinuousMonoidHom.toContinuousMonoidHom e
  let g := ContinuousMonoidHom.toContinuousMonoidHom e.symm
  ext x
  constructor
  · rintro ⟨d, hd, hdx⟩
    refine ⟨e.symm d, topDerived_map_le g 2 ⟨d, hd, rfl⟩, ?_⟩
    exact congrArg Subtype.val hdx
  · rintro ⟨d, hd, hdx⟩
    refine ⟨e d, topDerived_map_le f 2 ⟨d, hd, rfl⟩, ?_⟩
    exact Subtype.ext hdx

variable [CompactSpace P] [T2Space P] [T2Space Γ]

/-- The actual metabelian quotient of the restricted arithmetic group is
the literal arithmetic preimage in the original metabelian quotient. -/
noncomputable def arithmeticMetabelianPreimageEquiv
    (q : P →ₜ* Γ) (H : Subgroup Γ) [CompactSpace (H.comap q.toMonoidHom)] :
    ArithmeticMetabelianQuotient
      (ContinuousMonoidHom.restrictPreimage q H).toMonoidHom.ker ≃ₜ*
        H.comap (arithmeticMetabelianProjection q).toMonoidHom := by
  let N := arithmeticSecondDerived q.toMonoidHom.ker
  let U := H.comap q.toMonoidHom
  let K := arithmeticSecondDerived (ContinuousMonoidHom.restrictPreimage q H).toMonoidHom.ker
  have hK : K.map (ContinuousMulEquiv.refl U).toMulEquiv.toMonoidHom =
      N.subgroupOf U := by
    change K.map (MonoidHom.id U) = N.subgroupOf U
    rw [Subgroup.map_id]
    exact arithmeticSecondDerived_preimage q H
  exact (QuotientGroup.congrₜ K (N.subgroupOf U) (ContinuousMulEquiv.refl U) hK).trans
    (geometricQuotientPreimageEquiv q N (arithmeticSecondDerived_le q.toMonoidHom.ker) H)

/-- Arithmetic metabelian restriction retains the original representatives. -/
theorem arithmeticMetabelianPreimageEquiv_apply_mk
    (q : P →ₜ* Γ) (H : Subgroup Γ) [CompactSpace (H.comap q.toMonoidHom)]
    (x : H.comap q.toMonoidHom) :
    (arithmeticMetabelianPreimageEquiv q H
      (arithmeticMetabelianMk
        (ContinuousMonoidHom.restrictPreimage q H).toMonoidHom.ker x)).val =
      arithmeticMetabelianMk q.toMonoidHom.ker x.val := rfl

/-- The comparison preserves the original arithmetic label, without a
choice of lifts or a correcting conjugator. -/
theorem arithmeticMetabelianPreimageEquiv_over_base
    (q : P →ₜ* Γ) (H : Subgroup Γ) [CompactSpace (H.comap q.toMonoidHom)]
    (x : ArithmeticMetabelianQuotient
      (ContinuousMonoidHom.restrictPreimage q H).toMonoidHom.ker) :
    arithmeticMetabelianProjection q (arithmeticMetabelianPreimageEquiv q H x).val =
      (arithmeticMetabelianProjection (ContinuousMonoidHom.restrictPreimage q H) x).val := by
  obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective
    (arithmeticSecondDerived (ContinuousMonoidHom.restrictPreimage q H).toMonoidHom.ker) x
  rfl

end ProCGroups.Abelian.MixedAbelianProSigma

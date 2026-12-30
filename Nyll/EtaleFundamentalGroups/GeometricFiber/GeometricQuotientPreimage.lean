/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.GeometricFiber.MarkedArithmeticPreimage

/-!
# Geometric quotients commute with restriction of the arithmetic base

Kill an original normal subgroup contained in the geometric kernel, and restrict the
original arithmetic projection to the preimage of a subgroup of the base. The quotient of
that preimage is the literal preimage inside the original quotient. Every map below retains
the original representative.
-/

@[expose] public section

noncomputable section

namespace ProCGroups

universe u v

variable {P : Type u} {Γ : Type v}
  [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
  [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]

/-- The original quotient map, restricted to the two arithmetic preimages. -/
def geometricQuotientPreimageMap
    (q : P →ₜ* Γ) (N : Subgroup P) [N.Normal]
    (hN : N ≤ q.toMonoidHom.ker) (H : Subgroup Γ) :
    H.comap q.toMonoidHom →ₜ* H.comap (QuotientGroup.liftₜ N q hN).toMonoidHom where
  toFun x := ⟨QuotientGroup.mk' N x.val, x.property⟩
  map_one' := Subtype.ext (map_one (QuotientGroup.mk' N))
  map_mul' x y := Subtype.ext (map_mul (QuotientGroup.mk' N) x.val y.val)
  continuous_toFun :=
    (QuotientGroup.continuous_mk.comp continuous_subtypeVal).subtype_mk _

omit [IsTopologicalGroup P] [IsTopologicalGroup Γ] in
/-- Restriction kills exactly the original normal subgroup inside the preimage. -/
theorem geometricQuotientPreimageMap_ker
    (q : P →ₜ* Γ) (N : Subgroup P) [N.Normal]
    (hN : N ≤ q.toMonoidHom.ker) (H : Subgroup Γ) :
    (geometricQuotientPreimageMap q N hN H).toMonoidHom.ker =
      N.subgroupOf (H.comap q.toMonoidHom) := by
  ext x
  change (⟨QuotientGroup.mk' N x.val, x.property⟩ :
    H.comap (QuotientGroup.liftₜ N q hN).toMonoidHom) = 1 ↔ x.val ∈ N
  constructor
  · intro hx
    exact (QuotientGroup.eq_one_iff (N := N) x.val).mp (congrArg Subtype.val hx)
  · intro hx
    exact Subtype.ext ((QuotientGroup.eq_one_iff (N := N) x.val).mpr hx)

/-- The quotient of the original arithmetic preimage maps to the original quotient. -/
def geometricQuotientPreimageLift
    (q : P →ₜ* Γ) (N : Subgroup P) [N.Normal]
    (hN : N ≤ q.toMonoidHom.ker) (H : Subgroup Γ) :
    (H.comap q.toMonoidHom) ⧸ N.subgroupOf (H.comap q.toMonoidHom) →ₜ*
      H.comap (QuotientGroup.liftₜ N q hN).toMonoidHom :=
  QuotientGroup.liftₜ _ (geometricQuotientPreimageMap q N hN H)
    (geometricQuotientPreimageMap_ker q N hN H).symm.le

/-- Restriction of the base commutes with the actual geometric quotient. -/
noncomputable def geometricQuotientPreimageEquiv
    (q : P →ₜ* Γ) (N : Subgroup P) [N.Normal]
    (hN : N ≤ q.toMonoidHom.ker) (H : Subgroup Γ)
    [CompactSpace (H.comap q.toMonoidHom)] [T2Space (P ⧸ N)] :
    (H.comap q.toMonoidHom) ⧸ N.subgroupOf (H.comap q.toMonoidHom) ≃ₜ*
      H.comap (QuotientGroup.liftₜ N q hN).toMonoidHom := by
  let f := geometricQuotientPreimageLift q N hN H
  refine ContinuousMulEquiv.ofBijectiveCompactToT2 f.toMonoidHom f.continuous ?_
  constructor
  · exact (QuotientGroup.injective_lift_iff _
      (geometricQuotientPreimageMap q N hN H).toMonoidHom
      (geometricQuotientPreimageMap_ker q N hN H).symm.le).mpr
        (geometricQuotientPreimageMap_ker q N hN H).symm
  · intro y
    obtain ⟨x, hx⟩ := QuotientGroup.mk'_surjective N y.val
    have hxH : q x ∈ H := by
      change QuotientGroup.liftₜ N q hN (QuotientGroup.mk' N x) ∈ H
      rw [hx]
      exact y.property
    exact ⟨QuotientGroup.mk' _ ⟨x, hxH⟩, Subtype.ext hx⟩

omit [IsTopologicalGroup P] [IsTopologicalGroup Γ] in
/-- The comparison sends an original representative to the very same quotient class. -/
theorem geometricQuotientPreimageEquiv_apply_mk
    (q : P →ₜ* Γ) (N : Subgroup P) [N.Normal]
    (hN : N ≤ q.toMonoidHom.ker) (H : Subgroup Γ)
    [CompactSpace (H.comap q.toMonoidHom)] [T2Space (P ⧸ N)]
    (x : H.comap q.toMonoidHom) :
    (geometricQuotientPreimageEquiv q N hN H
      (QuotientGroup.mk' (N.subgroupOf (H.comap q.toMonoidHom)) x)).val =
        QuotientGroup.mk' N x.val := rfl

end ProCGroups

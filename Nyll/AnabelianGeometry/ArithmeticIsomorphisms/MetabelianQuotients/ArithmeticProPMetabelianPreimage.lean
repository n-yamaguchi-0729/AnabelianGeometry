/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.ProC.ArithmeticProPCoverRestriction
public import Nyll.EtaleFundamentalGroups.GeometricFiber.ArithmeticMetabelianPreimage
public import Nyll.EtaleFundamentalGroups.GeometricFiber.ArithmeticMetabelianCongruence

/-!
# Restriction of the actual arithmetic pro-p metabelian quotient

An open subgroup of the retained arithmetic base determines an original covering group.
Geometrically pro-p metabelianizing this group gives the literal preimage in the original
arithmetic pro-p metabelian quotient. Both quotient stages retain the original
representatives and base labels. In particular this applies to a finite constant-field
extension without lifting a given metabelian isomorphism to full fundamental groups.
-/

@[expose] public section

noncomputable section

namespace ProCGroups.ProC

open Abelian.MixedAbelianProSigma

universe u v

variable (p : ℕ) [Fact p.Prime]
  {P : Type u} {Γ : Type v}
  [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
  [CompactSpace P] [T2Space P] [TotallyDisconnectedSpace P]
  [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [T2Space Γ]
  (q : P →ₜ* Γ) (H : OpenSubgroup Γ)

/-- The actual inverse image of the chosen base subgroup after pro-p reduction. -/
def arithmeticProPBasePreimage : OpenSubgroup (ArithmeticProPQuotient p q.toMonoidHom.ker) :=
  H.comap (arithmeticProPProjection p q).toMonoidHom (arithmeticProPProjection p q).continuous

local instance compactArithmeticBaseOpen
    {A : Type*} [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
    [CompactSpace A] (U : OpenSubgroup A) : CompactSpace (U : Subgroup A) :=
  U.isClosed.isClosedEmbedding_subtypeVal.compactSpace

/-- The original cover and the original pro-p metabelian quotient commute
with restriction of the retained arithmetic base. -/
noncomputable def arithmeticProPMetabelianBasePreimageEquiv :
    ArithmeticProPMetabelianQuotient p
      (arithmeticProPCoverBase p q (arithmeticProPBasePreimage p q H)) ≃ₜ*
        (H : Subgroup Γ).comap (arithmeticProPMetabelianProjection p q).toMonoidHom := by
  let B := arithmeticProPBasePreimage p q H
  let : CompactSpace ((H : Subgroup Γ).comap
      (arithmeticProPProjection p q).toMonoidHom) := compactArithmeticBaseOpen B
  let q₁ := arithmeticProPProjection p (arithmeticProPCoverBase p q B)
  let q₂ : (B : Subgroup (ArithmeticProPQuotient p q.toMonoidHom.ker)) →ₜ* Γ :=
    (arithmeticProPProjection p q).comp
      { toMonoidHom := (B : Subgroup (ArithmeticProPQuotient p q.toMonoidHom.ker)).subtype
        continuous_toFun := continuous_subtypeVal }
  let q₃ := ContinuousMonoidHom.restrictPreimage (arithmeticProPProjection p q)
    (H : Subgroup Γ)
  let i : (H : Subgroup Γ) →ₜ* Γ := ⟨(H : Subgroup Γ).subtype, continuous_subtypeVal⟩
  let e₁ := arithmeticMetabelianCongr (arithmeticProPCoverEquiv p q B) q₁ q₂
    (arithmeticProPCoverEquiv_over_base p q B)
  let e₂ : ArithmeticMetabelianQuotient q₃.toMonoidHom.ker ≃ₜ*
      ArithmeticMetabelianQuotient q₂.toMonoidHom.ker :=
    arithmeticMetabelianBaseEmbeddingEquiv q₃ i Subtype.val_injective
  let e₃ := arithmeticMetabelianPreimageEquiv (arithmeticProPProjection p q)
    (H : Subgroup Γ)
  exact e₁.trans (e₂.symm.trans e₃)

/-- The full comparison sends each original arithmetic element to its original
two-stage quotient class. -/
theorem arithmeticProPMetabelianBasePreimageEquiv_apply_mk
    (x : (arithmeticProPCoverPreimage p q
      (arithmeticProPBasePreimage p q H) : Subgroup P)) :
    (arithmeticProPMetabelianBasePreimageEquiv p q H
      (arithmeticMetabelianMk
        (arithmeticProPProjection p (arithmeticProPCoverBase p q
          (arithmeticProPBasePreimage p q H))).toMonoidHom.ker
        (arithmeticProPMk p (arithmeticProPCoverBase p q
          (arithmeticProPBasePreimage p q H)).toMonoidHom.ker x))).val =
      arithmeticMetabelianMk (arithmeticProPProjection p q).toMonoidHom.ker
        (arithmeticProPMk p q.toMonoidHom.ker x.val) := rfl

/-- The comparison retains exactly the original arithmetic label. -/
theorem arithmeticProPMetabelianBasePreimageEquiv_over_base
    (x : ArithmeticProPMetabelianQuotient p
      (arithmeticProPCoverBase p q (arithmeticProPBasePreimage p q H))) :
    arithmeticProPMetabelianProjection p q
      (arithmeticProPMetabelianBasePreimageEquiv p q H x).val =
        arithmeticProPMetabelianProjection p
          (arithmeticProPCoverBase p q (arithmeticProPBasePreimage p q H)) x := by
  let q₀ := arithmeticProPCoverBase p q (arithmeticProPBasePreimage p q H)
  obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective
    (arithmeticSecondDerived (arithmeticProPProjection p q₀).toMonoidHom.ker) x
  obtain ⟨z, rfl⟩ := QuotientGroup.mk'_surjective
    (arithmeticProPKernel p q₀.toMonoidHom.ker) y
  rfl

end ProCGroups.ProC

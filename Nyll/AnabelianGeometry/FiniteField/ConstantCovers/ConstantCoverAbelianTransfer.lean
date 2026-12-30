/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.ConstantCovers.MarkedConstantCover
public import Nyll.ProCGroups.Abelian.FirstCoverCovariance
public import Nyll.ProCGroups.Topologies.ContinuousMonoidHom

/-!
# Original transfer on the actual finite constant covers

The selected lift of a finite constant cover identifies its fundamental group
with the original arithmetic inverse image. Original group transfer therefore
has a map into the abelianization of this actual covering group.

The marked mixed map already constructed on these same covers induces exactly
the original cover abelian map extracted from the first quotient. Computing
both maps on original first representatives proves this comparison. The
original transfer square is then a conclusion of first-cover covariance.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open ProCGroups.Abelian ProCGroups.Abelian.MixedAbelianProSigma
open ProCGroups.FiniteStepSolvableQuotients

namespace AnabelianGeometry.FiniteField.ArithmeticSection

universe u v

section SingleCover

variable (k κ : Type u) [Field k] [Finite k] [Field κ] [Algebra k κ]
  [IsSepClosure k κ] [IsSepClosed κ]
  (E : IntermediateField k κ)
  [IsFiniteEtale (Spec.map (CommRingCat.ofHom (algebraMap k E)))]
  {X : Scheme.{u}} [ConnectedSpace X] (f : X ⟶ Spec (.of k))
  {Ω : Type u} [Field Ω] [IsSepClosed Ω] (xi : Spec (.of Ω) ⟶ X)
  (G : OpenNormalSubgroup Gal(κ/k)) (hfix : E.fixingSubgroup = G.toSubgroup)

local notation "π" => arithmeticFundamentalGroupHom k κ f xi
local notation "pE" => arithmeticConstantFieldLift k E κ f xi
local notation "H" => OpenSubgroup.toSubgroup (OpenNormalSubgroup.toOpenSubgroup
  (arithmeticPreimageCover π G))
local notation "T" => constantCoverGroupEquivArithmeticPreimage
  k κ E f xi (OpenNormalSubgroup.toOpenSubgroup G) hfix

/-- Original topological transfer, with target the fundamental group of
the actual finite constant cover at its original selected lift. -/
def constantCoverOriginalTransfer :
    TopologicalAbelianization π₁ᵉᵗ(xi) →ₜ* TopologicalAbelianization π₁ᵉᵗ(pE) := by
  have : Finite (π₁ᵉᵗ(xi) ⧸ H) := Subgroup.quotient_finite_of_isOpen H
    (arithmeticPreimageCover π G).isOpen'
  exact (ContinuousMonoidHom.ofClass
    (TopologicalAbelianization.congr T).symm).comp
      (openNormalTransferTopologicalAbelianization (arithmeticPreimageCover π G))

omit [Finite k] in
/-- The target comparison retains the original group-theoretic transfer
into the literal arithmetic inverse-image subgroup. -/
theorem constantCoverOriginalTransfer_comparison :
    have _ : Finite (π₁ᵉᵗ(xi) ⧸ H) := Subgroup.quotient_finite_of_isOpen H
      (arithmeticPreimageCover π G).isOpen'
    ∀ z : TopologicalAbelianization π₁ᵉᵗ(xi),
      TopologicalAbelianization.congr T
          (constantCoverOriginalTransfer k κ E f xi G hfix z) =
        openNormalTransferTopologicalAbelianization (arithmeticPreimageCover π G) z := by
  intro hfinite z
  exact (TopologicalAbelianization.congr T).apply_symm_apply _

end SingleCover

section MarkedCovers

variable (k κ : Type u) [Field k] [Finite k] [Field κ] [Algebra k κ]
  [IsSepClosure k κ] [IsSepClosed κ]
  (E : IntermediateField k κ) [IsSepClosure E κ]
  [IsFiniteEtale (Spec.map (CommRingCat.ofHom (algebraMap k E)))]
  {X₁ X₂ : Scheme.{u}} [ConnectedSpace X₁] [ConnectedSpace X₂]
  (f₁ : X₁ ⟶ Spec (.of k)) (f₂ : X₂ ⟶ Spec (.of k))
  {Ω₁ Ω₂ : Type u} [Field Ω₁] [Field Ω₂] [IsSepClosed Ω₁] [IsSepClosed Ω₂]
  (xi₁ : Spec (.of Ω₁) ⟶ X₁) (xi₂ : Spec (.of Ω₂) ⟶ X₂)
  (G : OpenNormalSubgroup Gal(κ/k)) (hfix : E.fixingSubgroup = G.toSubgroup)
  (a : (OpenNormalSubgroup.toOpenSubgroup G) ≃ₜ* Gal(κ/E))
  (ha : ∀ (σ : (OpenNormalSubgroup.toOpenSubgroup G)) (x : κ), a σ x = (σ : Gal(κ/k)) x)
  (sigma : Set ℕ)

local notation "π₁" => arithmeticFundamentalGroupHom k κ f₁ xi₁
local notation "π₂" => arithmeticFundamentalGroupHom k κ f₂ xi₂
local notation "pE₁" => arithmeticConstantFieldLift k E κ f₁ xi₁
local notation "pE₂" => arithmeticConstantFieldLift k E κ f₂ xi₂
local notation "πE₁" => arithmeticFundamentalGroupHom E κ
  (Limits.pullback.fst (Spec.algebraMap k E) f₁) pE₁
local notation "πE₂" => arithmeticFundamentalGroupHom E κ
  (Limits.pullback.fst (Spec.algebraMap k E) f₂) pE₂
local notation "T₁" => constantCoverGroupEquivArithmeticPreimage
  k κ E f₁ xi₁ (OpenNormalSubgroup.toOpenSubgroup G) hfix
local notation "T₂" => constantCoverGroupEquivArithmeticPreimage
  k κ E f₂ xi₂ (OpenNormalSubgroup.toOpenSubgroup G) hfix

variable
  (e : ArithmeticQuotient sigma
      (arithmeticFundamentalGroupHom k κ f₁ xi₁).toMonoidHom.ker ≃ₜ*
    ArithmeticQuotient sigma
      (arithmeticFundamentalGroupHom k κ f₂ xi₂).toMonoidHom.ker)
  (he : ∀ x,
    arithmeticProjection sigma (arithmeticFundamentalGroupHom k κ f₂ xi₂) (e x) =
      arithmeticProjection sigma (arithmeticFundamentalGroupHom k κ f₁ xi₁) x)

local notation "e₁" => firstEquivOfMarked sigma π₁ π₂ e he
local notation "he₁" => firstEquivOfMarked_over_base sigma π₁ π₂ e he
local notation "eE" => constantCoverMarkedEquiv
  k κ E f₁ f₂ xi₁ xi₂ (OpenNormalSubgroup.toOpenSubgroup G) hfix a ha sigma e he
local notation "heE" => constantCoverMarkedEquiv_over_base
  k κ E f₁ f₂ xi₁ xi₂ (OpenNormalSubgroup.toOpenSubgroup G) hfix a ha sigma e he
local notation "α" => arithmeticAbelianEquivOfMarked sigma π₁ π₂ e he
local notation "αE" => arithmeticAbelianEquivOfMarked sigma πE₁ πE₂ eE heE
local notation "αH" => arithmeticPreimageCoverAbelianEquivOfFirst π₁ π₂ e₁ he₁ G

/-- The abelianization of the actual marked constant-cover map is the
same original arithmetic-cover abelian map. This equality is proved from
the literal first-quotient comparison on actual group representatives. -/
theorem constantCoverMarkedAbelian_comparison
    (z : TopologicalAbelianization π₁ᵉᵗ(pE₁)) :
    TopologicalAbelianization.congr T₂ (αE z) =
      αH (TopologicalAbelianization.congr T₁ z) := by
  obtain ⟨g, rfl⟩ := TopologicalAbelianization.surjective_mk π₁ᵉᵗ(pE₁) z
  let eE₁ := firstEquivOfMarked sigma πE₁ πE₂ eE heE
  obtain ⟨h, hh⟩ := QuotientGroup.mk'_surjective (arithmeticFirstKernel (πE₂).toMonoidHom.ker)
    (eE₁ (arithmeticFirstMk (πE₁).toMonoidHom.ker g))
  have hfirst := constantCoverMarkedEquiv_first
    k κ E f₁ f₂ xi₁ xi₂ (OpenNormalSubgroup.toOpenSubgroup G) hfix a ha sigma e he
      (arithmeticFirstMk (πE₁).toMonoidHom.ker g)
  change constantCoverFirstQuotientEquiv k κ E f₂ xi₂ (OpenNormalSubgroup.toOpenSubgroup G)
    hfix a ha
      (eE₁ (arithmeticFirstMk (πE₁).toMonoidHom.ker g)) = _ at hfirst
  rw [← hh] at hfirst
  have hliteral := congrArg (fun x : arithmeticPreimage
    (arithmeticFirstProjection π₂) (OpenNormalSubgroup.toOpenSubgroup G) => x.val) hfirst
  change (constantCoverFirstQuotientEquiv
      k κ E f₂ xi₂ (OpenNormalSubgroup.toOpenSubgroup G) hfix a ha
      (arithmeticFirstMk (πE₂).toMonoidHom.ker h) :
        ArithmeticFirstQuotient (π₂).toMonoidHom.ker) =
    e₁ (constantCoverFirstQuotientEquiv
      k κ E f₁ xi₁ (OpenNormalSubgroup.toOpenSubgroup G) hfix a ha
      (arithmeticFirstMk (πE₁).toMonoidHom.ker g) :
        ArithmeticFirstQuotient (π₁).toMonoidHom.ker) at hliteral
  have hg : (constantCoverFirstQuotientEquiv
      k κ E f₁ xi₁ (OpenNormalSubgroup.toOpenSubgroup G) hfix a ha
      (arithmeticFirstMk (πE₁).toMonoidHom.ker g) :
      ArithmeticFirstQuotient (π₁).toMonoidHom.ker) =
      arithmeticFirstMk (π₁).toMonoidHom.ker (T₁ g).val :=
    (constantCoverFirstQuotientEquiv_apply_mk
      k κ E f₁ xi₁ (OpenNormalSubgroup.toOpenSubgroup G) hfix a ha g).trans
      (congrArg (arithmeticFirstMk (π₁).toMonoidHom.ker)
        (constantCoverGroupEquivArithmeticPreimage_coe
          k κ E f₁ xi₁ (OpenNormalSubgroup.toOpenSubgroup G) hfix g).symm)
  have hh' : (constantCoverFirstQuotientEquiv
      k κ E f₂ xi₂ (OpenNormalSubgroup.toOpenSubgroup G) hfix a ha
      (arithmeticFirstMk (πE₂).toMonoidHom.ker h) :
      ArithmeticFirstQuotient (π₂).toMonoidHom.ker) =
      arithmeticFirstMk (π₂).toMonoidHom.ker (T₂ h).val :=
    (constantCoverFirstQuotientEquiv_apply_mk
      k κ E f₂ xi₂ (OpenNormalSubgroup.toOpenSubgroup G) hfix a ha h).trans
      (congrArg (arithmeticFirstMk (π₂).toMonoidHom.ker)
        (constantCoverGroupEquivArithmeticPreimage_coe
          k κ E f₂ xi₂ (OpenNormalSubgroup.toOpenSubgroup G) hfix h).symm)
  have hgh : e₁ (arithmeticFirstMk (π₁).toMonoidHom.ker (T₁ g).val) =
      arithmeticFirstMk (π₂).toMonoidHom.ker (T₂ h).val := by
    exact (congrArg e₁ hg.symm).trans (hliteral.symm.trans hh')
  change TopologicalAbelianization.congr T₂
      (arithmeticAbelianEquivOfFirst (πE₁).toMonoidHom.ker (πE₂).toMonoidHom.ker eE₁
        (TopologicalAbelianization.mk π₁ᵉᵗ(pE₁) g)) = _
  have hcover : TopologicalAbelianization.congr T₂
      (arithmeticAbelianEquivOfFirst (πE₁).toMonoidHom.ker (πE₂).toMonoidHom.ker eE₁
        (TopologicalAbelianization.mk π₁ᵉᵗ(pE₁) g)) =
      TopologicalAbelianization.mk (arithmeticPreimageCover π₂ G).toSubgroup (T₂ h) :=
    (congrArg (TopologicalAbelianization.congr T₂)
      (arithmeticAbelianEquivOfFirst_mk_of_first_eq
        (πE₁).toMonoidHom.ker (πE₂).toMonoidHom.ker eE₁ g h hh.symm)).trans
      (TopologicalAbelianization.congr_apply_mk T₂ h)
  have hpreimage : αH
      (TopologicalAbelianization.congr T₁ (TopologicalAbelianization.mk π₁ᵉᵗ(pE₁) g)) =
      TopologicalAbelianization.mk (arithmeticPreimageCover π₂ G).toSubgroup (T₂ h) :=
    (congrArg αH (TopologicalAbelianization.congr_apply_mk T₁ g)).trans
      (arithmeticPreimageCoverAbelianEquivOfFirst_mk_of_first_eq
        π₁ π₂ e₁ he₁ G (T₁ g) (T₂ h) hgh)
  exact hcover.trans hpreimage.symm

/-- Original transfer into the actual finite constant covers commutes
with the marked mixed isomorphisms reconstructed from the same input. -/
theorem constantCoverMarkedAbelian_transfer
    (z : TopologicalAbelianization π₁ᵉᵗ(xi₁)) :
    αE (constantCoverOriginalTransfer k κ E f₁ xi₁ G hfix z) =
      constantCoverOriginalTransfer k κ E f₂ xi₂ G hfix (α z) := by
  have : Finite (π₁ᵉᵗ(xi₁) ⧸ (arithmeticPreimageCover π₁ G).toSubgroup) :=
    Subgroup.quotient_finite_of_isOpen (arithmeticPreimageCover π₁ G).toSubgroup
      (arithmeticPreimageCover π₁ G).isOpen'
  have : Finite (π₁ᵉᵗ(xi₂) ⧸ (arithmeticPreimageCover π₂ G).toSubgroup) :=
    Subgroup.quotient_finite_of_isOpen (arithmeticPreimageCover π₂ G).toSubgroup
      (arithmeticPreimageCover π₂ G).isOpen'
  apply (TopologicalAbelianization.congr T₂).injective
  rw [constantCoverMarkedAbelian_comparison,
    constantCoverOriginalTransfer_comparison, constantCoverOriginalTransfer_comparison]
  exact arithmeticPreimageCoverAbelianEquivOfFirst_transfer π₁ π₂ e₁ he₁ G z

end MarkedCovers

end AnabelianGeometry.FiniteField.ArithmeticSection

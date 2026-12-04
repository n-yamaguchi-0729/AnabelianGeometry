module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.EtaleFundamentalGroups.GeometricFiber.TwoPrimeSetArithmetic
public import Nyll.AnabelianGeometry.GeometricFundamentalGroup.TwoPrimeSetExactSequence
public import Nyll.ProCGroups.Abelian.SigmaCoverImage
public import Nyll.ProCGroups.Abelian.FirstQuotientGeometricKernel
public import Nyll.ProCGroups.Abelian.IntrinsicFirstQuotient
public import Nyll.ProCGroups.Abelian.TopologicalAbelianizationFunctoriality

/-! # The intrinsic abelian geometric quotient of the marked mixed arithmetic group -/

@[expose] public section

noncomputable section

namespace ProCGroups.Abelian.MixedAbelianProSigma.TwoPrimeSet

open ProC FiniteGroupClass

universe u v

variable (sigma sigma' : Set ℕ)

local instance markedKernel_compactSpace
    {P : Type u} [Group P] [TopologicalSpace P] [IsTopologicalGroup P] [T2Space P]
    {Γ : Type v} [Group Γ] [TopologicalSpace Γ] (π : P →ₜ* Γ)
    [CompactSpace π.toMonoidHom.ker] :
    CompactSpace (arithmeticProjection sigma sigma' π).toMonoidHom.ker :=
  Function.Surjective.compactSpace
    (geometricKernelMap sigma sigma' π).continuous_toFun
    (geometricKernelMap_surjective sigma sigma' π)

section OneMarking

variable {P : Type u} [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
  [T2Space P]
  {Γ : Type v} [Group Γ] [TopologicalSpace Γ]
  (π : P →ₜ* Γ) [CompactSpace π.toMonoidHom.ker]

local notation "D" => π.toMonoidHom.ker
local notation "Q" => ArithmeticQuotient sigma sigma' π.toMonoidHom.ker
local notation "E" => MonoidHom.ker (ContinuousMonoidHom.toMonoidHom
  (arithmeticProjection sigma sigma' π))

section Geometric

variable [TotallyDisconnectedSpace P]

/-- The full abelian pro-`sigma'` quotient of the original geometric group
is the topological abelianization of the kernel of the retained marking. -/
def abelianGeometricKernelEquiv :
    AbelianProSigmaQuotient sigma' D ≃ₜ* TopologicalAbelianization E := by
  let k := geometricKernelMap sigma sigma' π
  have hk : Function.Surjective k := geometricKernelMap_surjective sigma sigma' π
  let e := geometricKernelEquiv sigma sigma' π
  let r := abelianProjection (G := D) sigma sigma'
  let s := (TopologicalAbelianization.mkₜ E).comp k
  have hQ : HasOpenNormalBasisInClass (sigmaGroup sigma') (Quotient (G := D) sigma sigma') :=
    (quotient_hasOpenNormalBasisInClass (G := D) sigma sigma').mono (fun {_} _ h => h.2)
  have hA := hQ.of_surjective (sigmaGroup_formation sigma')
    ((TopologicalAbelianization.mkₜ E).comp (ContinuousMonoidHom.toContinuousMonoidHom e))
    ((TopologicalAbelianization.surjective_mk E).comp e.surjective)
  let f := AbelianProSigmaQuotient.lift sigma' s hA
  let g := TopologicalAbelianization.lift
    (r.comp (ContinuousMonoidHom.toContinuousMonoidHom e.symm))
  have hf (d : D) : f (AbelianProSigmaQuotient.mk sigma' D d) =
      TopologicalAbelianization.mk E (k d) := rfl
  have hg (d : D) : g (TopologicalAbelianization.mk E (k d)) =
      AbelianProSigmaQuotient.mk sigma' D d := by
    change r (e.symm (k d)) = _
    have hd : e (mk sigma sigma' d) = k d := geometricKernelEquiv_apply_mk sigma sigma' π d
    rw [← hd, e.symm_apply_apply]
    exact abelianProjection_apply_mk sigma sigma' d
  exact ContinuousMulEquiv.ofHomInv f g
    (by
      intro a
      obtain ⟨d, rfl⟩ := AbelianProSigmaQuotient.surjective_mk sigma' D a
      change g (f (AbelianProSigmaQuotient.mk sigma' D d)) = _
      rw [hf, hg])
    (by
      intro a
      obtain ⟨x, rfl⟩ := TopologicalAbelianization.surjective_mk E a
      obtain ⟨d, rfl⟩ := hk x
      change f (g (TopologicalAbelianization.mk E (k d))) = _
      rw [hg, hf])

/-- The intrinsic abelianization acts on representatives by the original
arithmetic quotient map. -/
@[simp] theorem abelianGeometricKernelEquiv_apply_mk (d : D) :
    abelianGeometricKernelEquiv sigma sigma' π (AbelianProSigmaQuotient.mk sigma' D d) =
      TopologicalAbelianization.mk E (geometricKernelMap sigma sigma' π d) := rfl

/-- Passing to the mixed quotient preserves conjugation by the original
ambient representative on the full abelian pro-`sigma'` geometric group. -/
theorem abelianGeometricKernelEquiv_conjugation (g : P) (a : AbelianProSigmaQuotient sigma' D) :
    abelianGeometricKernelEquiv sigma sigma' π (abelianConjugation sigma' D g a) =
      conjugationTopologicalAbelianizationContinuousAut E (arithmeticMk sigma sigma' D g)
        (abelianGeometricKernelEquiv sigma sigma' π a) := by
  obtain ⟨d, rfl⟩ := AbelianProSigmaQuotient.surjective_mk sigma' D a
  let q : P →ₜ* Q := arithmeticMk sigma sigma' D
  change abelianGeometricKernelEquiv sigma sigma' π
      (AbelianProSigmaQuotient.mk sigma' D (Subgroup.conjNormalContinuousMulEquiv D g d)) =
    conjugationTopologicalAbelianizationContinuousAut E (q g)
      (abelianGeometricKernelEquiv sigma sigma' π (AbelianProSigmaQuotient.mk sigma' D d))
  rw [abelianGeometricKernelEquiv_apply_mk, abelianGeometricKernelEquiv_apply_mk]
  change TopologicalAbelianization.mk E
      (geometricKernelMap sigma sigma' π (Subgroup.conjNormalContinuousMulEquiv D g d)) =
    TopologicalAbelianization.mk E
      (Subgroup.conjNormalContinuousMulEquiv E (q g) (geometricKernelMap sigma sigma' π d))
  apply congrArg (TopologicalAbelianization.mk E)
  apply Subtype.ext
  change q (g * d.val * g⁻¹) = q g * q d.val * (q g)⁻¹
  rw [map_mul, map_mul, map_inv]

end Geometric

/-- The intrinsic arithmetic first quotient has the full abelian pro-`sigma'`
geometric kernel. -/
abbrev ArithmeticAbelianQuotient := ArithmeticFirstQuotient E

/-- The canonical first projection of the mixed arithmetic quotient. -/
def arithmeticAbelianFirstMk : Q →ₜ* ArithmeticAbelianQuotient sigma sigma' π :=
  arithmeticFirstMk E

/-- The original arithmetic map to the intrinsic first quotient. -/
def arithmeticAbelianMk : P →ₜ* ArithmeticAbelianQuotient sigma sigma' π :=
  (arithmeticAbelianFirstMk sigma sigma' π).comp (arithmeticMk sigma sigma' D)

/-- The original arithmetic map passes through the mixed quotient. -/
@[simp] theorem arithmeticAbelianMk_apply (g : P) :
    arithmeticAbelianMk sigma sigma' π g =
      arithmeticAbelianFirstMk sigma sigma' π (arithmeticMk sigma sigma' D g) := rfl

/-- Every first-quotient class has a mixed arithmetic representative. -/
theorem arithmeticAbelianFirstMk_surjective :
    Function.Surjective (arithmeticAbelianFirstMk sigma sigma' π) :=
  QuotientGroup.mk'_surjective (arithmeticFirstKernel E)

/-- Every first-quotient class has an original arithmetic representative. -/
theorem arithmeticAbelianMk_surjective : Function.Surjective (arithmeticAbelianMk sigma sigma' π) :=
  (arithmeticAbelianFirstMk_surjective sigma sigma' π).comp
    (arithmeticMk_surjective sigma sigma' D)

/-- The intrinsic first quotient retains the original arithmetic marking. -/
def arithmeticAbelianProjection : ArithmeticAbelianQuotient sigma sigma' π →ₜ* Γ :=
  arithmeticFirstProjection (arithmeticProjection sigma sigma' π)

/-- On mixed representatives, the first arithmetic marking is the retained marking. -/
@[simp] theorem arithmeticAbelianProjection_apply_firstMk (b : Q) :
    arithmeticAbelianProjection sigma sigma' π (arithmeticAbelianFirstMk sigma sigma' π b) =
      arithmeticProjection sigma sigma' π b := rfl

/-- On original representatives, the first arithmetic marking is the original marking. -/
@[simp] theorem arithmeticAbelianProjection_apply_mk (g : P) :
    arithmeticAbelianProjection sigma sigma' π (arithmeticAbelianMk sigma sigma' π g) = π g := rfl

variable [TotallyDisconnectedSpace P]

/-- Identify the original full abelian pro-`sigma'` group with the actual
geometric kernel of the intrinsic arithmetic first quotient. -/
def arithmeticAbelianGeometricEquiv :
    AbelianProSigmaQuotient sigma' D ≃ₜ*
      (arithmeticAbelianProjection sigma sigma' π).toMonoidHom.ker :=
  (abelianGeometricKernelEquiv sigma sigma' π).trans
    (arithmeticFirstGeometricEquiv (arithmeticProjection sigma sigma' π))

/-- A geometric representative in the intrinsic abelian quotient is its
image under the original arithmetic quotient map. -/
@[simp] theorem arithmeticAbelianGeometricEquiv_apply_mk (d : D) :
    ((arithmeticAbelianGeometricEquiv sigma sigma' π
      (AbelianProSigmaQuotient.mk sigma' D d)) : ArithmeticAbelianQuotient sigma sigma' π) =
      arithmeticAbelianMk sigma sigma' π (d : P) := rfl

/-- Under the intrinsic geometric identification, the original action is
conjugation by the same arithmetic representative in the first quotient. -/
theorem arithmeticAbelianGeometricEquiv_conjugation
    (g : P) (a : AbelianProSigmaQuotient sigma' D) :
    arithmeticAbelianGeometricEquiv sigma sigma' π (abelianConjugation sigma' D g a) =
      MulAut.conjNormal (arithmeticAbelianMk sigma sigma' π g)
        (arithmeticAbelianGeometricEquiv sigma sigma' π a) := by
  change arithmeticFirstGeometricEquiv (arithmeticProjection sigma sigma' π)
      (abelianGeometricKernelEquiv sigma sigma' π (abelianConjugation sigma' D g a)) =
    MulAut.conjNormal (arithmeticFirstMk E (arithmeticMk sigma sigma' D g))
      (arithmeticFirstGeometricEquiv (arithmeticProjection sigma sigma' π)
        (abelianGeometricKernelEquiv sigma sigma' π a))
  rw [abelianGeometricKernelEquiv_conjugation, arithmeticFirstGeometricEquiv_conjugation]

end OneMarking

section EqualLabels

variable {P : Type u} [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
  {Γ : Type v} [Group Γ] [TopologicalSpace Γ]
  (π : P →ₜ* Γ) [CompactSpace π.toMonoidHom.ker]

/-- Two original lifts with the same arithmetic label act identically on
the full abelian pro-`sigma'` geometric group. -/
theorem abelianConjugation_eq_of_projection_eq {g h : P} (hh : π g = π h)
    (a : AbelianProSigmaQuotient sigma' π.toMonoidHom.ker) :
    abelianConjugation sigma' π.toMonoidHom.ker g a =
      abelianConjugation sigma' π.toMonoidHom.ker h a := by
  let D := π.toMonoidHom.ker
  have hclass : QuotientGroup.mk' D g = QuotientGroup.mk' D h := by
    apply QuotientGroup.eq_iff_div_mem.mpr
    change π (g / h) = 1
    rw [map_div, hh, div_self']
  change quotientAbelianConjugation sigma' D (QuotientGroup.mk' D g) a =
    quotientAbelianConjugation sigma' D (QuotientGroup.mk' D h) a
  rw [hclass]

end EqualLabels

end ProCGroups.Abelian.MixedAbelianProSigma.TwoPrimeSet

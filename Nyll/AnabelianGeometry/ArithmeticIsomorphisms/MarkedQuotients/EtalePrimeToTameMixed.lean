/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.MarkedQuotients.TameArithmeticProjection
public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.MarkedQuotients.TwoPrimeSetSurjective
public import Nyll.EtaleFundamentalGroups.GeometricFiber.ArithmeticSurjective
public import Nyll.EtaleFundamentalGroups.GeometricFiber.TwoPrimeSetArithmetic
public import Nyll.EtaleFundamentalGroups.Inertia.Tame.BoundaryWildProSigmaImage
public import Nyll.EtaleFundamentalGroups.Tame.FundamentalGroup
public import Nyll.ProCGroups.Abelian.SigmaMixedQuotient
public import Nyll.ProCGroups.FiniteGroups.TwoPrimeSetFormation
public import Nyll.ProCGroups.ProC.OpenNormalSubgroups.ProCGroup

/-!
# Prime-to-characteristic tame quotients of a marked étale mixed quotient

The wild kernel maps into the geometric kernel, which is pro-Σ′ in the
two-prime-set quotient. If the characteristic is outside Σ′ this image is trivial.
The comparison thus preserves the original arithmetic marking, even when the
étale mixed quotient retains the characteristic in its abelianization.
-/

public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.FiniteEtale CategoryTheory
open ProCGroups ProCGroups.ProC ProCGroups.Abelian.MixedAbelianProSigma

namespace EtaleFundamentalGroups.Tame

universe u

variable (k κ : Type u) [Field k] [Field κ] [Algebra k κ]
  [IsAlgClosure k κ] [IsSepClosure k κ]
  {C U : Scheme.{u}} [IsIntegral C] [IsIntegral U]
  (c : C ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 c]
  (j : U ⟶ C) [IsOpenImmersion j]
  {Ω : Type u} [Field Ω] [IsSepClosed Ω] (x : Spec (.of Ω) ⟶ U)
  (p : ℕ) [Fact p.Prime] [CharP k p]

local notation "π" => arithmeticFundamentalGroupHom k κ (j ≫ c) x
local notation "ρ" => tameArithmeticProjection k κ c j x

/-- The wild kernel dies after retaining a prime-to-characteristic geometric
two-prime-set quotient inside the arithmetic fundamental group. -/
theorem tameProjection_ker_le_arithmeticTwoPrimeSet
    (sigma sigma' : Set ℕ) (hp : p ∉ sigma') :
    (tameProjection c j x).toMonoidHom.ker ≤
      TwoPrimeSet.arithmeticKernel sigma sigma' (π).toMonoidHom.ker := by
  let q := TwoPrimeSet.arithmeticMk sigma sigma' (π).toMonoidHom.ker
  let D := (TwoPrimeSet.arithmeticProjection sigma sigma' π).toMonoidHom.ker
  have hD : HasOpenNormalBasisInClass (FiniteGroupClass.sigmaGroup sigma') D := by
    have h := HasOpenNormalBasisInClass.ofContinuousMulEquiv
      (TwoPrimeSet.quotient_hasOpenNormalBasisInClass sigma sigma')
      (TwoPrimeSet.geometricKernelEquiv sigma sigma' π)
    exact h.mono (fun hG => hG.2)
  have hq : (tameProjection c j x).ker ≤ D.comap q.toMonoidHom :=
    fun _ hg => tameProjection_ker_le_arithmetic k κ c j x hg
  intro g hg
  have h : q g = 1 := tameProjection_ker_le_of_proSigma_image c j p hp D hD x q hq hg
  exact (QuotientGroup.eq_one_iff g).mp h

/-- Taking the specified two-prime-set quotient of the marked étale mixed group
agrees with taking it directly on the tame group. The comparison identifies
the two images of every original étale element. -/
theorem exists_tameTwoPrimeSetEquiv_of_mixedProjection
    (tau sigma sigma' : Set ℕ) (hsub : sigma ⊆ tau) (hp : p ∉ sigma') :
    let m := arithmeticProjection tau π
    ∃ e : TwoPrimeSet.ArithmeticQuotient sigma sigma' m.toMonoidHom.ker ≃ₜ*
        TwoPrimeSet.ArithmeticQuotient sigma sigma' (ρ).toMonoidHom.ker,
      (∀ g, e (TwoPrimeSet.arithmeticMk sigma sigma' m.toMonoidHom.ker
          (arithmeticMk tau (π).toMonoidHom.ker g)) =
        TwoPrimeSet.arithmeticMk sigma sigma' (ρ).toMonoidHom.ker (tameProjection c j x g)) ∧
      ∀ z, TwoPrimeSet.arithmeticProjection sigma sigma' ρ (e z) =
        TwoPrimeSet.arithmeticProjection sigma sigma' m z := by
  intro m
  obtain ⟨A, hA, ha⟩ := TwoPrimeSet.exists_arithmeticEquiv_of_surjective sigma sigma'
    π m (arithmeticMk tau (π).toMonoidHom.ker)
    (QuotientGroup.mk'_surjective (arithmeticKernel tau (π).toMonoidHom.ker))
    (fun _ => rfl) (TwoPrimeSet.arithmeticMk_mixed_ker_le sigma sigma' π tau hsub)
  obtain ⟨B, hB, hb⟩ := TwoPrimeSet.exists_arithmeticEquiv_of_surjective sigma sigma'
    π ρ (tameProjection c j x) (tameProjection_surjective c j x)
    (tameArithmeticProjection_apply_projection k κ c j x)
    (tameProjection_ker_le_arithmeticTwoPrimeSet k κ c j x p sigma sigma' hp)
  refine ⟨A.symm.trans B, ?_, ?_⟩
  · intro g
    rw [ContinuousMulEquiv.trans_apply, ← hA, A.symm_apply_apply, hB]
  · intro z
    rw [ContinuousMulEquiv.trans_apply, hb, ← ha, A.apply_symm_apply]

variable {D V : Scheme.{u}} [IsIntegral D] [IsIntegral V]
  (d : D ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 d]
  (i : V ⟶ D) [IsOpenImmersion i]
  {Λ : Type u} [Field Λ] [IsSepClosed Λ] (y : Spec (.of Λ) ⟶ V)

local notation "π₂" => arithmeticFundamentalGroupHom k κ (i ≫ d) y
local notation "ρ₂" => tameArithmeticProjection k κ d i y

/-- A marked étale mixed isomorphism yields a marked isomorphism on any tame
two-prime-set quotient with smaller first prime set and second prime set
avoiding the characteristic. -/
theorem exists_tameTwoPrimeSetEquiv_of_markedEtaleMixed
    (tau sigma sigma' : Set ℕ) (hsub : sigma ⊆ tau) (hp : p ∉ sigma')
    (e : ArithmeticQuotient tau (π).toMonoidHom.ker ≃ₜ*
      ArithmeticQuotient tau (π₂).toMonoidHom.ker)
    (he : ∀ z, arithmeticProjection tau π₂ (e z) = arithmeticProjection tau π z) :
    ∃ E : TwoPrimeSet.ArithmeticQuotient sigma sigma' (ρ).toMonoidHom.ker ≃ₜ*
        TwoPrimeSet.ArithmeticQuotient sigma sigma' (ρ₂).toMonoidHom.ker,
      ∀ z, TwoPrimeSet.arithmeticProjection sigma sigma' ρ₂ (E z) =
        TwoPrimeSet.arithmeticProjection sigma sigma' ρ z := by
  obtain ⟨A, _, ha⟩ := exists_tameTwoPrimeSetEquiv_of_mixedProjection
    k κ c j x p tau sigma sigma' hsub hp
  obtain ⟨B, _, hb⟩ := exists_tameTwoPrimeSetEquiv_of_mixedProjection
    k κ d i y p tau sigma sigma' hsub hp
  let a := arithmeticProjection tau π
  let b := arithmeticProjection tau π₂
  let F := TwoPrimeSet.arithmeticCongr sigma sigma' a b e he
  refine ⟨A.symm.trans (F.trans B), ?_⟩
  intro z
  change TwoPrimeSet.arithmeticProjection sigma sigma' ρ₂ (B (F (A.symm z))) = _
  rw [hb, TwoPrimeSet.arithmeticCongr_over_base, ← ha, A.apply_symm_apply]

end EtaleFundamentalGroups.Tame

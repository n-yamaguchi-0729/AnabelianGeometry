/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.ProC.MaximalQuotients.ArithmeticProPQuotient
public import Nyll.ProCGroups.Abelian.FirstQuotientGeometricKernel
public import Nyll.AnabelianGeometry.WeightFiltration.RationalConfigurations.BareRationalCuspDecompositionProjection
public import Nyll.EtaleFundamentalGroups.GeometricFiber.ArithmeticKernelEquivalence
public import Nyll.ProCGroups.ProC.MaximalQuotients.ResidualEquivalence

/-! # The actual geometrically pro-p abelian arithmetic group and cusp images -/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.PreGaloisCategory AlgebraicGeometry AlgebraicCurve
open AlgebraicGeometry.ProjSpace AlgebraicGeometry.FiniteEtale
open ProCGroups ProCGroups.ProC ProCGroups.Abelian
open ProCGroups.Abelian.MixedAbelianProSigma
open AnabelianGeometry.WeightFiltration
open scoped RatFunc

namespace AlgebraicGeometry.ProjSpace

attribute [local instance] MvPolynomial.gradedAlgebra Polynomial.algebra

local instance compactFirstCuspProjectionKernel
    {A B : Type*} [Group A] [TopologicalSpace A] [CompactSpace A]
    [Group B] [TopologicalSpace B] [T2Space B] (q : A →ₜ* B) :
    CompactSpace q.toMonoidHom.ker :=
  (ContinuousMonoidHom.isClosed_ker q).isClosedEmbedding_subtypeVal.compactSpace

variable (k κ : Type) [Field k] [CharZero k] [Field κ] [Algebra k κ] [IsAlgClosure k κ]
  (s : Finset (Projectivization k (k × k)))
  (Ω : Type) [Field Ω] [IsAlgClosed Ω]
  [Algebra (originalFieldGeometricScheme k κ s).functionField Ω]
  (p : ℕ) [Fact p.Prime]

/-- The original arithmetic marking used in the first quotient. -/
abbrev rationalConfigurationFirstOriginalProjection :=
  arithmeticFundamentalGroupHom k κ ((rationalConfigurationOpen s).ι ≫ π k 1)
    (rationalConfigurationArithmeticBasePoint k κ s Ω)

/-- First arithmetic quotient of the actual open rational chart. -/
abbrev rationalConfigurationArithmeticProPAbelianGroup :=
  let q := rationalConfigurationFirstOriginalProjection k κ s Ω
  ArithmeticFirstQuotient (arithmeticProPProjection p q).toMonoidHom.ker

/-- Original arithmetic representatives in the first quotient. -/
abbrev rationalConfigurationArithmeticProPAbelianMk :
    rationalConfigurationArithmeticGroup k κ s Ω →ₜ*
      rationalConfigurationArithmeticProPAbelianGroup k κ s Ω p :=
  let q := rationalConfigurationFirstOriginalProjection k κ s Ω
  (arithmeticFirstMk (arithmeticProPProjection p q).toMonoidHom.ker).comp
    (arithmeticProPMk p q.toMonoidHom.ker)

/-- The first quotient retains the actual Galois labels. -/
abbrev rationalConfigurationArithmeticProPAbelianProjection :
    rationalConfigurationArithmeticProPAbelianGroup k κ s Ω p →ₜ* Gal(κ/k) :=
  arithmeticFirstProjection
    (arithmeticProPProjection p (rationalConfigurationFirstOriginalProjection k κ s Ω))

@[simp] theorem rationalConfigurationArithmeticProPAbelianProjection_mk
    (g : rationalConfigurationArithmeticGroup k κ s Ω) :
    rationalConfigurationArithmeticProPAbelianProjection k κ s Ω p
        (rationalConfigurationArithmeticProPAbelianMk k κ s Ω p g) =
      rationalConfigurationFirstOriginalProjection k κ s Ω g := rfl

/-- A geometric element of the first arithmetic quotient has an original
geometric fundamental-group representative. -/
theorem rationalConfigurationArithmeticProPAbelian_geometric_mk_exists
    (g : rationalConfigurationArithmeticProPAbelianGroup k κ s Ω p)
    (hg : rationalConfigurationArithmeticProPAbelianProjection k κ s Ω p g = 1) :
    ∃ z : rationalConfigurationGeometricGroup k κ s Ω,
      rationalConfigurationArithmeticProPAbelianMk k κ s Ω p
        (rationalConfigurationGeometricInclusion k κ s Ω z) = g := by
  let F := rationalConfigurationArithmeticProPAbelianMk k κ s Ω p
  have hF : Function.Surjective F :=
    (QuotientGroup.mk'_surjective _).comp (QuotientGroup.mk'_surjective _)
  obtain ⟨y, rfl⟩ := hF g
  let q := rationalConfigurationFirstOriginalProjection k κ s Ω
  let E := geometricFundamentalGroupKernelEquiv k κ (rationalConfigurationOpen s : Scheme)
    ((rationalConfigurationOpen s).ι ≫ π k 1)
    ((originalFieldGeometricScheme k κ s).genericExtensionMorphism Ω)
  obtain ⟨z, hz⟩ := E.surjective (⟨y, hg⟩ : q.toMonoidHom.ker)
  exact ⟨z, congrArg (fun a : q.toMonoidHom.ker => F a.val) hz⟩

/-- The native kernel of the marked first quotient is the primary geometric
abelianization of this same original configuration. -/
def rationalConfigurationArithmeticProPAbelianKernelEquiv :
    TopologicalAbelianization (rationalConfigurationGeometricGroup k κ s Ω ⧸
      proCResidualCore (FiniteGroupClass.pGroup p)
        (rationalConfigurationGeometricGroup k κ s Ω)) ≃ₜ*
      (rationalConfigurationArithmeticProPAbelianProjection k κ s Ω p).toMonoidHom.ker :=
  let E := geometricFundamentalGroupKernelEquiv k κ (rationalConfigurationOpen s : Scheme)
    ((rationalConfigurationOpen s).ι ≫ π k 1)
    ((originalFieldGeometricScheme k κ s).genericExtensionMorphism Ω)
  let q := rationalConfigurationFirstOriginalProjection k κ s Ω
  let e := (residualQuotientContinuousMulEquiv (FiniteGroupClass.pGroup_hereditary p) E).trans
    (arithmeticProPGeometricEquiv p q)
  (TopologicalAbelianization.congr e).trans
    (arithmeticFirstGeometricEquiv (arithmeticProPProjection p q))

/-- The native primary kernel equivalence retains the original representative. -/
theorem rationalConfigurationArithmeticProPAbelianKernelEquiv_mk
    (g : rationalConfigurationGeometricGroup k κ s Ω) :
    let G := rationalConfigurationGeometricGroup k κ s Ω
    (rationalConfigurationArithmeticProPAbelianKernelEquiv k κ s Ω p
      (TopologicalAbelianization.mk _ (QuotientGroup.mk'
        (proCResidualCore (FiniteGroupClass.pGroup p) G) g))).val =
    rationalConfigurationArithmeticProPAbelianMk k κ s Ω p
      (rationalConfigurationGeometricInclusion k κ s Ω g) := by
  intro G
  rw [rationalConfigurationArithmeticProPAbelianKernelEquiv, ContinuousMulEquiv.trans_apply,
    TopologicalAbelianization.congr_apply_mk, arithmeticFirstGeometricEquiv_apply_mk]
  rfl

section Cusp

variable [Field.FG k] [CharZero κ] [IsAlgClosed κ]
  [IsAlgClosure (originalFieldGeometricScheme k κ s).functionField Ω]

/-- The first-quotient image of the very same normalization-prime decomposition group. -/
abbrev rationalConfigurationProPAbelianDecomposition (a : s) :
    Subgroup (rationalConfigurationArithmeticProPAbelianGroup k κ s Ω p) :=
  (rationalConfigurationChosenDecomposition k κ s Ω
    (rationalConfigurationBoundaryPlace k κ s a)).map
      (rationalConfigurationArithmeticProPAbelianMk k κ s Ω p).toMonoidHom

/-- Rational cusp decomposition images continue to surject onto the same absolute Galois group. -/
theorem rationalConfigurationProPAbelianDecomposition_surjective (a : s) :
    Function.Surjective (fun d : rationalConfigurationProPAbelianDecomposition k κ s Ω p a =>
      rationalConfigurationArithmeticProPAbelianProjection k κ s Ω p d.val) := by
  intro σ
  obtain ⟨d, hd⟩ := rationalConfigurationChosenDecomposition_arithmetic_surjective
    k κ s Ω (rationalConfigurationBoundaryPlace k κ s a) σ
  let F := rationalConfigurationArithmeticProPAbelianMk k κ s Ω p
  exact ⟨⟨F d.val, ⟨d.val, d.property, rfl⟩⟩, hd⟩

end Cusp

section Marked

variable (t : Finset (Projectivization k (k × k)))
  (Ω₂ : Type) [Field Ω₂] [IsAlgClosed Ω₂]
  [Algebra (originalFieldGeometricScheme k κ t).functionField Ω₂]
  (β : rationalConfigurationArithmeticProPAbelianGroup k κ s Ω p ≃ₜ*
    rationalConfigurationArithmeticProPAbelianGroup k κ t Ω₂ p)
  (hβ : ∀ g, rationalConfigurationArithmeticProPAbelianProjection k κ t Ω₂ p (β g) =
    rationalConfigurationArithmeticProPAbelianProjection k κ s Ω p g)

/-- A marked arithmetic isomorphism induces the literal isomorphism of the
two original primary geometric abelianizations. -/
def rationalConfigurationMarkedFirstPrimaryEquiv :=
  let E₁ := rationalConfigurationArithmeticProPAbelianKernelEquiv k κ s Ω p
  let E₂ := rationalConfigurationArithmeticProPAbelianKernelEquiv k κ t Ω₂ p
  let q₁ := rationalConfigurationArithmeticProPAbelianProjection k κ s Ω p
  let q₂ := rationalConfigurationArithmeticProPAbelianProjection k κ t Ω₂ p
  (E₁.trans (kernelContinuousMulEquiv β q₁.toMonoidHom q₂.toMonoidHom hβ)).trans E₂.symm

/-- Corresponding original representatives are carried to their original
classes by the induced geometric isomorphism. -/
theorem rationalConfigurationMarkedFirstPrimaryEquiv_apply_mk
    (g₁ : rationalConfigurationGeometricGroup k κ s Ω)
    (g₂ : rationalConfigurationGeometricGroup k κ t Ω₂)
    (hg : β (rationalConfigurationArithmeticProPAbelianMk k κ s Ω p
      (rationalConfigurationGeometricInclusion k κ s Ω g₁)) =
      rationalConfigurationArithmeticProPAbelianMk k κ t Ω₂ p
        (rationalConfigurationGeometricInclusion k κ t Ω₂ g₂)) :
    let G₁ := rationalConfigurationGeometricGroup k κ s Ω
    let G₂ := rationalConfigurationGeometricGroup k κ t Ω₂
    rationalConfigurationMarkedFirstPrimaryEquiv k κ s Ω p t Ω₂ β hβ
      (TopologicalAbelianization.mk _ (QuotientGroup.mk'
        (proCResidualCore (FiniteGroupClass.pGroup p) G₁) g₁)) =
    TopologicalAbelianization.mk _ (QuotientGroup.mk'
      (proCResidualCore (FiniteGroupClass.pGroup p) G₂) g₂) := by
  intro G₁ G₂
  let E₁ := rationalConfigurationArithmeticProPAbelianKernelEquiv k κ s Ω p
  let E₂ := rationalConfigurationArithmeticProPAbelianKernelEquiv k κ t Ω₂ p
  let q₁ := rationalConfigurationArithmeticProPAbelianProjection k κ s Ω p
  let q₂ := rationalConfigurationArithmeticProPAbelianProjection k κ t Ω₂ p
  let x₁ := TopologicalAbelianization.mk _ (QuotientGroup.mk'
    (proCResidualCore (FiniteGroupClass.pGroup p) G₁) g₁)
  let x₂ := TopologicalAbelianization.mk _ (QuotientGroup.mk'
    (proCResidualCore (FiniteGroupClass.pGroup p) G₂) g₂)
  change E₂.symm (kernelContinuousMulEquiv β q₁.toMonoidHom q₂.toMonoidHom hβ (E₁ x₁)) = x₂
  apply E₂.injective
  rw [E₂.apply_symm_apply]
  apply Subtype.ext
  change β (E₁ x₁).val = (E₂ x₂).val
  exact (congrArg β (rationalConfigurationArithmeticProPAbelianKernelEquiv_mk k κ s Ω p g₁)).trans
    (hg.trans (rationalConfigurationArithmeticProPAbelianKernelEquiv_mk k κ t Ω₂ p g₂).symm)

end Marked

end AlgebraicGeometry.ProjSpace

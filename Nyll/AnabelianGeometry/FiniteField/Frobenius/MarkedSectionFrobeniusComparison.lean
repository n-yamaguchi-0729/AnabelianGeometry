/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.Frobenius.SectionFrobeniusEquivalence
public import Nyll.AnabelianGeometry.FiniteField.PointSections.SectionClassTransport
public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.MarkedQuotients.MarkedFullAbelianization
public import Nyll.ProCGroups.ProC.Quotients.ClosedNormal
public import Nyll.ProCGroups.Abelian.FirstQuotientGeometricKernel

/-! # Marked section transport from its abelianized Frobenius value -/

public section

noncomputable section

open ProCGroups ProCGroups.Abelian ProCGroups.Abelian.MixedAbelianProSigma

namespace AnabelianGeometry.FiniteField.ArithmeticSection

universe u v

variable (k κ : Type u) [Field k] [Fintype k] [Field κ] [Algebra k κ]
  [Algebra.IsAlgebraic k κ] [IsAlgClosed κ]
  {P Q : Type v} [Group P] [TopologicalSpace P] [IsTopologicalGroup P] [T2Space P] [CompactSpace P]
  [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [T2Space Q] [CompactSpace Q]
  [TotallyDisconnectedSpace Q]
  (π : P →ₜ* Gal(κ/k)) (π' : Q →ₜ* Gal(κ/k))
  [CompactSpace π.toMonoidHom.ker] [CompactSpace π'.toMonoidHom.ker]
  (sigma : Set ℕ)
  (Φ : ArithmeticQuotient sigma π.toMonoidHom.ker ≃ₜ*
    ArithmeticQuotient sigma π'.toMonoidHom.ker)
  (hΦ : ∀ a, arithmeticProjection sigma π' (Φ a) = arithmeticProjection sigma π a)

local notation "G" => (⊤ : OpenSubgroup Gal(κ/k))
local notation "Frob" =>
  (Subtype.mk (FiniteField.frobeniusAlgEquivOfAlgebraic k κ) (by trivial) : G)
local notation "D" => π.toMonoidHom.ker
local notation "D'" => π'.toMonoidHom.ker
local notation "π₁" => arithmeticFirstProjection π
local notation "π'₁" => arithmeticFirstProjection π'

/-- Marked transport of two actual section classes agrees if their
Frobenius evaluations agree in the original tame abelianizations. -/
theorem geometricSectionClassesTransportEquiv_of_markedFrobenius
    (s : ArithmeticSection π₁ G) (t : ArithmeticSection π'₁ G)
    (h : originalAbelianEquivOfMarked sigma π π' Φ hΦ
        (arithmeticFirstToAbelianization D (s.hom Frob)) =
      arithmeticFirstToAbelianization D' (t.hom Frob)) :
    let e₁ : ArithmeticFirstQuotient D ≃ₜ* ArithmeticFirstQuotient D' :=
      firstEquivOfMarked sigma π π' Φ hΦ
    let h₁ : ∀ a : ArithmeticFirstQuotient D, π'₁ (e₁ a) = π₁ a := fun a =>
      firstEquivOfMarked_over_base (P' := Q) (Γ := Gal(κ/k)) sigma π π' Φ hΦ a
    geometricSectionClassesTransportEquiv (π := π₁) (π' := π'₁) e₁ h₁ G
      (Quotient.mk (geometricConjugacySetoid π₁ G) s) =
        Quotient.mk (geometricConjugacySetoid π'₁ G) t := by
  intro e₁ h₁
  have : TotallyDisconnectedSpace (ArithmeticFirstQuotient D') :=
    ProCGroups.totallyDisconnectedSpace_quotient_closedNormal (arithmeticFirstKernel D')
      (arithmeticFirstKernel_isClosed D')
  rw [geometricSectionClassesTransportEquiv_apply]
  apply (geometricSectionAbelianizedFrobeniusEquiv k κ π'₁).injective
  apply Subtype.ext
  rw [geometricSectionAbelianizedFrobeniusEquiv_apply,
    geometricSectionAbelianizedFrobeniusEquiv_apply]
  apply (arithmeticFirstAbelianizationEquiv D').injective
  rw [arithmeticFirstAbelianizationEquiv_apply_mk, arithmeticFirstAbelianizationEquiv_apply_mk]
  change arithmeticFirstToAbelianization D' (e₁ (s.hom Frob)) =
    arithmeticFirstToAbelianization D' (t.hom Frob)
  exact (originalAbelianEquivOfMarked_toAbelianization sigma π π' Φ hΦ
    (s.hom Frob)).symm.trans h

end AnabelianGeometry.FiniteField.ArithmeticSection

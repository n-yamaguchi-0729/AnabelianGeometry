/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.MarkedAffineIsomParameter
public import Nyll.SchemeTheory.Morphisms.AffineGeometricTangentFiniteEtale
public import Mathlib.RingTheory.FiniteStability

/-! # Finite étaleness of the actual generic isomorphism parameters -/

@[expose] public section

noncomputable section

universe u

open MvPolynomial
open scoped TensorProduct

namespace AnabelianGeometry.WeightFiltration

section ScalarExtensionPoints

variable {R L S V E : Type u} [CommRing R] [CommRing L] [CommRing S]
  [Algebra R L] [Algebra R S] [Algebra L S] [IsScalarTower R L S]

/-- Points of the actual base change of a parameter ring are solutions of the
original equations in the test algebra. This comparison retains the original
coefficient map and does not require reindexing the equations. -/
def markedParameterScalarExtensionPoints (equations : E → MvPolynomial V R) :
    ((L ⊗[R] (MvPolynomial V R ⧸ markedIsomEquationIdeal equations)) →ₐ[L] S) ≃
      {x : V → S // ∀ i, aeval x (equations i) = 0} :=
  (AlgHom.liftEquiv R L _ S).symm.trans (markedIsomQuotientAlgHomEquiv equations S)

@[simp] theorem markedParameterScalarExtensionPoints_apply
    (equations : E → MvPolynomial V R)
    (f : (L ⊗[R] (MvPolynomial V R ⧸ markedIsomEquationIdeal equations)) →ₐ[L] S) (v : V) :
    (markedParameterScalarExtensionPoints equations f).val v =
      f ((1 : L) ⊗ₜ[R] Ideal.Quotient.mkₐ R (markedIsomEquationIdeal equations) (X v)) := rfl

end ScalarExtensionPoints

section GenericFiniteEtale

variable {R K L V E : Type u} [CommRing R] [Field K] [Field L] [IsAlgClosed L]
  [Algebra R K] [Algebra K L] [Algebra R L] [IsScalarTower R K L] [Finite V]

/-- Vanishing of the geometric dual-number solutions of the original parameter
equations proves finite étaleness of their actual scalar extension to the
chosen generic field by testing its geometric points in the specified
algebraically closed extension. -/
theorem markedParameter_finite_etale_of_geometric_dualNumber_solution_constant
    (equations : E → MvPolynomial V R)
    (hConstant : ∀ (x : V → L) (y : V → DualNumber L),
      (∀ i, aeval x (equations i) = 0) → (∀ i, aeval y (equations i) = 0) →
      (∀ v, (y v).fst = x v) → y = fun v => TrivSqZeroExt.inl (x v)) :
    let D := MvPolynomial V R ⧸ markedIsomEquationIdeal equations
    Module.Finite K (K ⊗[R] D) ∧ Algebra.Etale K (K ⊗[R] D) := by
  intro D
  have : Algebra.FiniteType R D := Algebra.FiniteType.quotient R (markedIsomEquationIdeal equations)
  have hTangent (x : (K ⊗[R] D) →ₐ[K] L) :
      Subsingleton {f : (K ⊗[R] D) →ₐ[K] DualNumber L //
        (TrivSqZeroExt.fstHom K L L).comp f = x} := by
    let point := markedParameterScalarExtensionPoints equations x
    let liftEquiv : ((K ⊗[R] D) →ₐ[K] DualNumber L) ≃
        {y : V → DualNumber L // ∀ i, aeval y (equations i) = 0} :=
      markedParameterScalarExtensionPoints equations
    have hLift (f : {f : (K ⊗[R] D) →ₐ[K] DualNumber L //
        (TrivSqZeroExt.fstHom K L L).comp f = x}) :
        (liftEquiv f.val).val = fun v => TrivSqZeroExt.inl (point.val v) := by
      apply hConstant point.val (liftEquiv f.val).val point.property (liftEquiv f.val).property
      intro v
      let z : K ⊗[R] D := (1 : K) ⊗ₜ[R]
        Ideal.Quotient.mkₐ R (markedIsomEquationIdeal equations) (X v)
      change (f.val z).fst = x z
      exact DFunLike.congr_fun f.property z
    refine ⟨fun f g => Subtype.ext (liftEquiv.injective (Subtype.ext ?_))⟩
    exact (hLift f).trans (hLift g).symm
  exact Algebra.finite_etale_of_subsingleton_geometricPointLifts
    (K := K) (A := K ⊗[R] D) (L := L) hTangent

end GenericFiniteEtale

end AnabelianGeometry.WeightFiltration

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JacobianVarieties.Kummer.OpenKummerGenericRootLift

/-!
# Generic-function coordinates on original arithmetic Kummer fibers

The local root/h coordinate is multiplied by the actual generic value of h.
The resulting coordinate has nth power equal to the specified generic value
of w, and retains the original root-scaling and generic Galois actions.
-/

@[expose] public section

universe u

noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.PreGaloisCategory
open JacobianVarieties.Kummer Opposite TopologicalSpace
open scoped FintypeCatDiscrete

namespace AlgebraicCurve.CurveModel.OpenKummer

/-- The original arithmetic Kummer fiber is the full set of roots of the
actual generic value of `w`. Both the existing root-scaling and the original
generic Galois action are retained under the same coordinate equivalence. -/
theorem exists_arithmeticKummerFiber_genericRootEquiv
    {K F : Type u} [Field K] [Field F] [Algebra K F]
    (M : CurveModel K F) (S : Set (Place K F)) (n : ℕ+)
    (w : Pic0.openKummerUnits K F S n)
    {X : Scheme.{u}} [IsIntegral X] [CompactSpace X]
    (j : X ⟶ M.C) [IsOpenImmersion j] (hj : DenseRange j)
    (hi : ∀ (y : X) (x : closedPoints M.C), x.val = j y → M.placeOfPoint x ∉ S)
    (hn : IsUnit ((n : ℕ) : K))
    {Ω : Type u} [Field Ω] [IsSepClosed Ω] [Algebra X.functionField Ω]
    [IsSepClosure X.functionField Ω] :
    let η := Spec.map (CommRingCat.ofHom (algebraMap X.functionField Ω))
    let ξ := η ≫ X.fromSpecStalk (genericPoint X)
    let W := M.openKummerCover S n hn w j hj hi
    let g := j.denseFieldMap hj (M.ffEquiv (w.val : F))
    let := kummerGeometricRootAction M S n w j hj hi hn ξ
    ∃ e : (FiniteEtale.fiber ξ).obj W ≃
        {β : Ω // β ^ (n : ℕ) = algebraMap X.functionField Ω g},
      (∀ (ζ : rootsOfUnity (n : ℕ) K) x,
        (e (ζ • x)).val = pointScalar (j ≫ M.toBase) ξ (ζ.val : K) * (e x).val) ∧
      ∀ (σ : Ω ≃ₐ[X.functionField] Ω) x,
        (e (FiniteEtale.fundamentalGroupHom (X.fromSpecStalk (genericPoint X)) η
          (toAut (FiniteEtale.fiber η) (Ω ≃ₐ[X.functionField] Ω) σ) • x)).val =
          σ (e x).val := by
  obtain ⟨e, hscale, hgal, -⟩ :=
    exists_arithmeticKummerFiber_genericRootEquiv_with_lift (Ω := Ω) M S n w j hj hi hn
  exact ⟨e, hscale, hgal⟩

end AlgebraicCurve.CurveModel.OpenKummer

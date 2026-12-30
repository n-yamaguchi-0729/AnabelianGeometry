/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.BoundaryInertia.FixedLabelKummerCuspCoordinates
public import Nyll.AnabelianGeometry.WeightFiltration.BoundaryInertia.RationalAffineComplementCuspValue
public import Nyll.AnabelianGeometry.KummerTheory.CorrectedKummerTorsorComparison

/-! # Unit-valued specialization on the original affine-complement fiber -/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.PreGaloisCategory AlgebraicGeometry
open AlgebraicGeometry.ProjSpace AlgebraicGeometry.FiniteEtale AlgebraicCurve
open AnabelianGeometry.KummerTheory
open scoped RatFunc

namespace AnabelianGeometry.WeightFiltration

attribute [local instance] Classical.propDecidable MvPolynomial.gradedAlgebra Polynomial.algebra

/-- Specialization at the actual finite cusp gives a root coordinate on the
original torsor with scalar `1 - c / b`. Its action uses the fixed label
already chosen at the original arithmetic basepoint. -/
theorem rationalConfiguration_affineComplement_cuspRootCoordinate
    (k κ : Type) [Field k] [CharZero k] [Field.FG k] [Field κ] [CharZero κ]
    [IsAlgClosed κ] [Algebra k κ] [IsAlgClosure k κ]
    (s : Finset (Projectivization k (k × k))) (a i : s) (b : kˣ)
    (Ω : Type) [Field Ω] [IsAlgClosed Ω]
    [Algebra (originalFieldGeometricScheme k κ s).functionField Ω]
    [IsAlgClosure (originalFieldGeometricScheme k κ s).functionField Ω]
    (α : Gal(κ/k)) (hα : RationalConfigurationKummerLabel k κ s Ω α)
    (n : ℕ+)
    (u : Pic0.openKummerUnits k (RatFunc k)
      ((projectiveLineRatFuncModel k).openBoundaryPlaces (rationalConfigurationOpen s).ι) n)
    (hu : (u.val : RatFunc k) = affineComplementCoordinate b)
    (hgeom : ∀ P : Place κ (RatFunc κ),
      P.ord (algebraMap (RatFunc k) (RatFunc κ) (u.val : RatFunc k)) =
        (if P = (rationalConfigurationBoundaryPlace k κ s a).val then 1 else 0) -
        (if P = (rationalConfigurationBoundaryPlace k κ s i).val then 1 else 0))
    (W : FiniteEtale (rationalConfigurationOpen s : Scheme))
    (ts : Torsor (rootsOfUnity (n : ℕ) κ)
      ((fiber (rationalConfigurationArithmeticBasePoint k κ s Ω)).obj W))
    (c : s) (hca : c ≠ a) (hci : c ≠ i) (hc : c.val.rep.2 ≠ 0)
    (d : kˣ) (hd : (d : k) = 1 - (c.val.rep.1 / c.val.rep.2) / (b : k)) :
    let X : Scheme := (rationalConfigurationOpen s : Scheme)
    let : Algebra X.functionField Ω := rationalConfigurationOriginalAmbientAlgebra k κ s Ω
    let : Algebra (RatFunc k) Ω := rationalConfigurationArithmeticAmbientAlgebra k κ s Ω
    let : Algebra κ Ω := rationalConfigurationConstantAmbientAlgebra k κ s Ω
    let : IsSepClosure X.functionField Ω :=
      (rationalConfigurationOriginalField_suppliers k κ s Ω).2.2.2.2.1
    let xi := rationalConfigurationArithmeticBasePoint k κ s Ω
    let q := arithmeticFundamentalGroupHom k κ ((rationalConfigurationOpen s).ι ≫ π k 1) xi
    let P := rationalConfigurationBoundaryPlace k κ s c
    ArithmeticFiberRootCoordinate κ X Ω (n : ℕ) W xi
      (algebraMap (RatFunc k) Ω (u.val : RatFunc k)) (algebraMap κ Ω) ts →
    ∃ S : (fiber xi).obj W → κˣ,
      (∀ y, S y ^ (n : ℕ) = Units.map (algebraMap k κ).toMonoidHom d) ∧
      (∀ (ζ : rootsOfUnity (n : ℕ) κ) y,
        S (ts.toMulAction.toSMul.smul ζ y) = (galoisRootRelabelling (n : ℕ) α ζ).val * S y) ∧
      ∀ (γ : rationalConfigurationArithmeticGroup k κ s Ω),
        γ ∈ rationalConfigurationChosenDecomposition k κ s Ω P →
        ∀ y, S (γ • y) = q γ • S y := by
  intro X originalAlgebra arithmeticAlgebra constantAlgebra originalSepClosure xi q P hcoord
  have hpair (V : Place κ (RatFunc κ)) :
      V.ord (algebraMap (RatFunc k) (RatFunc κ) (u.val : RatFunc k)) =
        (1 : ℤ) * ((if V = (rationalConfigurationBoundaryPlace k κ s a).val then 1 else 0) -
          (if V = (rationalConfigurationBoundaryPlace k κ s i).val then 1 else 0)) := by
    rw [one_mul]
    exact hgeom V
  obtain ⟨hu0, S, hpow, hscale, hact⟩ :=
    rationalConfiguration_pair_thirdCusp_fiberCoordinates_fixed_label k κ s a i Ω α hα
      1 n u hpair W ts hcoord c hca hci
  have hvalue := rationalConfiguration_chosenCusp_affineComplement_ordZeroValue
    k κ s b c hc u.val hu hu0
  have hd' (x : (fiber xi).obj W) : S x ^ (n : ℕ) = algebraMap k κ (d : k) :=
    (hpow x).trans (congrArg (algebraMap k κ) (hvalue.trans hd.symm))
  have hne (x : (fiber xi).obj W) : S x ≠ 0 := by
    intro hx
    apply (map_ne_zero (algebraMap k κ)).mpr d.ne_zero
    rw [← hd' x, hx, zero_pow n.ne_zero]
  refine ⟨fun x => Units.mk0 (S x) (hne x), ?_, ?_, ?_⟩
  · intro x
    apply Units.ext
    exact hd' x
  · intro ζ x
    apply Units.ext
    exact hscale ζ x
  · intro γ hγ x
    apply Units.ext
    exact hact γ hγ x

end AnabelianGeometry.WeightFiltration

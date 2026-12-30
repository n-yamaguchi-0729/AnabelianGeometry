/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.ProjectiveSpace.Basic
public import Mathlib.Algebra.Algebra.Equiv
public import Mathlib.Algebra.Algebra.Subalgebra.Lattice
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
public import Mathlib.AlgebraicGeometry.OpenImmersion
public import Mathlib.Tactic.FinCases
import Mathlib.Algebra.MvPolynomial.Equiv
import Nyll.SchemeTheory.ProjectiveSpace.BaseChange

/-!
# The affine coordinate chart of the projective line

The degree-zero homogeneous localization of `R[T₀,T₁]` at `T₁` is identified
with `R[t]`, with `t` mapping to `T₀ / T₁`. The polynomial description of the
standard projective chart has one variable in this case. Taking spectra gives
the scheme chart over an arbitrary commutative base ring.

This chart is used in the proof of Proposition 2.5 of Ryoji Shimizu and
Naganori Yamaguchi,
[On branched coverings of the projective line over the integers](https://arxiv.org/abs/2608.15057v1).
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry

namespace ArithmeticProjectiveLine

universe u

attribute [local instance] MvPolynomial.gradedAlgebra

/-- The projective line as the projective spectrum of a graded polynomial ring. -/
abbrev ProjectiveLine (R : Type u) [CommRing R] : Scheme.{u} :=
  Proj (MvPolynomial.homogeneousSubmodule (Fin 2) R)

/-- The homogeneous coordinate ring of the chart `T₁ ≠ 0`. -/
abbrev StandardChartRing (R : Type u) [CommRing R] : Type u :=
  HomogeneousLocalization.Away (MvPolynomial.homogeneousSubmodule (Fin 2) R)
    (MvPolynomial.X (1 : Fin 2))

/-- The complement of the section at infinity, defined as a genuine scheme open. -/
def infinityComplement (R : Type u) [CommRing R] : (ProjectiveLine R).Opens :=
  Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin 2) R)
    (MvPolynomial.X (1 : Fin 2))

/-- Evaluation at the homogeneous coordinate ratio is a bijection onto the standard chart ring. -/
theorem standardChart_aeval_bijective (R : Type u) [CommRing R] :
    Function.Bijective (Polynomial.aeval (ProjSpace.ratio R 1 1 0) :
      Polynomial R →ₐ[R] StandardChartRing R) := by
  let : Unique {j : Fin 2 // j ≠ 1} :=
    { default := ⟨0, by decide⟩
      uniq := by
        rintro ⟨j, hj⟩
        apply Subtype.ext
        fin_cases j
        · rfl
        · exact (hj rfl).elim }
  let e : Polynomial R ≃ₐ[R] StandardChartRing R :=
    (MvPolynomial.uniqueAlgEquiv R {j : Fin 2 // j ≠ 1}).symm.trans
      (Stacks.SymmetricAway.chartAlgEquiv (R := R) (1 : Fin 2))
  have he : e.toAlgHom = Polynomial.aeval (ProjSpace.ratio R 1 1 0) := by
    apply Polynomial.algHom_ext
    change Stacks.SymmetricAway.chartAlgEquiv (R := R) (1 : Fin 2)
      (Polynomial.eval₂ MvPolynomial.C
        (MvPolynomial.X (default : {j : Fin 2 // j ≠ 1})) Polynomial.X) = _
    rw [Polynomial.eval₂_X, Polynomial.aeval_X]
    exact Stacks.SymmetricAway.toChart_X (R := R) (1 : Fin 2) ⟨0, by decide⟩
  rw [← he]
  exact e.bijective

/-- The standard chart ring is the polynomial algebra in the ratio `T₀ / T₁`. -/
def standardChartEquiv (R : Type u) [CommRing R] :
    Polynomial R ≃ₐ[R] StandardChartRing R :=
  AlgEquiv.ofBijective (Polynomial.aeval (ProjSpace.ratio R 1 1 0))
    (standardChart_aeval_bijective R)

/-- The affine coordinate maps to the homogeneous coordinate ratio. -/
theorem standardChartEquiv_X (R : Type u) [CommRing R] :
    standardChartEquiv R Polynomial.X = ProjSpace.ratio R 1 1 0 := by
  rw [standardChartEquiv, AlgEquiv.ofBijective_apply, Polynomial.aeval_X]

/-- The standard chart is the spectrum of a one-variable polynomial ring. -/
def standardAffineChartIso (R : Type u) [CommRing R] :
    (infinityComplement R).toScheme ≅ Spec (CommRingCat.of (Polynomial R)) :=
  Proj.basicOpenIsoSpec (MvPolynomial.homogeneousSubmodule (Fin 2) R)
      (MvPolynomial.X (1 : Fin 2))
        (Stacks.AlgebraicGeometry.ProjPolyChart.X_mem_one R 1 1) one_pos ≪≫
    Scheme.Spec.mapIso (standardChartEquiv R).toRingEquiv.toCommRingCatIso.op

/-- The usual affine chart as a morphism into the actual projective line. -/
def standardChartEmbedding (R : Type u) [CommRing R] :
    Spec (CommRingCat.of (Polynomial R)) ⟶ ProjectiveLine R :=
  (Scheme.Spec.mapIso (standardChartEquiv R).toRingEquiv.toCommRingCatIso.op).inv ≫
    Proj.awayι (MvPolynomial.homogeneousSubmodule (Fin 2) R)
      (MvPolynomial.X (1 : Fin 2)) (Stacks.AlgebraicGeometry.ProjPolyChart.X_mem_one R 1 1) one_pos

instance (R : Type u) [CommRing R] : IsOpenImmersion (standardChartEmbedding R) := by
  unfold standardChartEmbedding
  infer_instance

/-- The image of the affine chart is exactly the complement of infinity. -/
theorem standardChartEmbedding_opensRange (R : Type u) [CommRing R] :
    (standardChartEmbedding R).opensRange = infinityComplement R := by
  unfold standardChartEmbedding infinityComplement
  rw [Scheme.Hom.opensRange_comp_of_isIso, Proj.opensRange_awayι]

end ArithmeticProjectiveLine

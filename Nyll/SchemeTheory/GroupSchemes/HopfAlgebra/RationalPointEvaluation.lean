/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.GroupSchemes.HopfAlgebra.FiniteGroupFunctions
public import Nyll.SchemeTheory.GroupSchemes.HopfAlgebra.Flatness
public import Mathlib.RingTheory.Artinian.Module
public import Mathlib.RingTheory.Bialgebra.Hom
public import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! # Evaluation at all rational points of a finite Hopf algebra -/

@[expose] public section

noncomputable section

open scoped FiniteGroupFunctions TensorProduct
open WithConv

namespace HopfAlgebra

open AbelianVarieties.NOSProofs.HopfFaithfulFlatness.SpectrumSurjectivity
  (algHom_eq_of_ker_eq)

variable (k B : Type*) [Field k] [CommRing B] [Bialgebra k B]

local notation "H" => WithConv (B →ₐ[k] k)

private theorem point_surjective (x : H) : Function.Surjective x.ofConv := by
  intro a
  exact ⟨algebraMap k B a, by
    simp only [AlgHom.commutes, Algebra.algebraMap_self_apply]⟩

/-- The kernels of the actual rational points embed their carrier into the
finite prime spectrum of the coordinate algebra. -/
theorem finite_convolutionRationalPoints [Module.Finite k B] : Finite H := by
  have : IsArtinianRing B := IsArtinianRing.of_finite k B
  let toPrime (x : H) : PrimeSpectrum B :=
    ⟨RingHom.ker x.ofConv.toRingHom, RingHom.ker_isPrime _⟩
  apply Finite.of_injective toPrime
  intro x y hxy
  apply WithConv.ofConv_injective
  exact algHom_eq_of_ker_eq x.ofConv y.ofConv (congrArg PrimeSpectrum.asIdeal hxy)

/-- Restriction of functions to the constant set of all actual rational points. -/
def rationalPointEvaluation : B →ₐ[k] (H → k) :=
  AlgHom.pi fun x => x.ofConv

@[simp]
theorem rationalPointEvaluation_apply (a : B) (x : H) :
    rationalPointEvaluation k B a x = x.ofConv a :=
  rfl

/-- The distinct rational points have pairwise coprime kernels, so their
coordinates lift simultaneously from the original finite algebra. -/
theorem rationalPointEvaluation_surjective [Module.Finite k B] :
    Function.Surjective (rationalPointEvaluation k B) := by
  classical
  have : Finite H := finite_convolutionRationalPoints k B
  let : Fintype H := Fintype.ofFinite H
  let I (x : H) : Ideal B := RingHom.ker x.ofConv.toRingHom
  have hcoprime : Pairwise (fun x y : H => IsCoprime (I x) (I y)) := by
    intro x y hxy
    have : (I x).IsMaximal :=
      RingHom.ker_isMaximal_of_surjective x.ofConv.toRingHom (point_surjective k B x)
    have : (I y).IsMaximal :=
      RingHom.ker_isMaximal_of_surjective y.ofConv.toRingHom (point_surjective k B y)
    apply Ideal.isCoprime_of_isMaximal
    intro h
    exact hxy (WithConv.ofConv_injective (algHom_eq_of_ker_eq x.ofConv y.ofConv h))
  let e (x : H) : (B ⧸ I x) ≃+* k :=
    x.ofConv.toRingHom.quotientKerEquivOfSurjective (point_surjective k B x)
  intro a
  obtain ⟨b, hb⟩ := Ideal.pi_quotient_surjective hcoprime (fun x => (e x).symm (a x))
  refine ⟨b, funext fun x => ?_⟩
  calc
    rationalPointEvaluation k B b x = e x (Ideal.Quotient.mk (I x) b) :=
      (RingHom.quotientKerEquivOfSurjective_apply_mk
        (f := x.ofConv.toRingHom) (point_surjective k B x) b).symm
    _ = e x ((e x).symm (a x)) := congrArg (e x) (hb x)
    _ = a x := (e x).apply_symm_apply (a x)

/-- The coefficient indexed by two rational points is obtained by evaluating
the two tensor factors at those points. -/
theorem rationalPointEvaluation_tensorCoeffs
    (points : Fintype H) (z : B ⊗[k] B) (x y : H) :
    let : Fintype H := points
    FiniteGroupFunctions.tensorCoeffs k H
      (Algebra.TensorProduct.map (rationalPointEvaluation k B)
        (rationalPointEvaluation k B) z) y x =
    Algebra.TensorProduct.lift x.ofConv y.ofConv (fun _ _ => Commute.all _ _) z := by
  intro pointFintype
  induction z using TensorProduct.inductionOn with
  | tmul a b =>
      simp only [Algebra.TensorProduct.map_tmul, FiniteGroupFunctions.tensorCoeffs_tmul,
        Algebra.TensorProduct.lift_tmul, rationalPointEvaluation_apply]
  | add z w hz hw => simp only [map_add, Pi.add_apply, hz, hw]

/-- Evaluation on all convolution points respects the group law, since
pullback along multiplication on the constant group is convolution. -/
def rationalPointEvaluationBialgHom (points : Fintype H) :
    let : Fintype H := points
    B →ₐc[k] (H → k) := by
  intro pointFintype
  refine BialgHom.ofAlgHom (rationalPointEvaluation k B) ?_ ?_
  · apply AlgHom.ext
    intro a
    change Coalgebra.counit (R := k) (rationalPointEvaluation k B a) = Coalgebra.counit (R := k) a
    rw [FiniteGroupFunctions.counit_apply, rationalPointEvaluation_apply]
    change (1 : H) a = _
    rw [AlgHom.convOne_apply, Algebra.algebraMap_self_apply]
  · apply AlgHom.ext
    intro a
    apply (FiniteGroupFunctions.tensorCoeffs k H).injective
    funext y x
    change FiniteGroupFunctions.tensorCoeffs k H
        (Algebra.TensorProduct.map (rationalPointEvaluation k B)
          (rationalPointEvaluation k B) (Coalgebra.comul (R := k) a)) y x =
      FiniteGroupFunctions.tensorCoeffs k H
        (Coalgebra.comul (R := k) (rationalPointEvaluation k B a)) y x
    rw [rationalPointEvaluation_tensorCoeffs k B pointFintype,
      FiniteGroupFunctions.tensorCoeffs_comul, rationalPointEvaluation_apply]
    exact (AlgHom.convMul_apply x y a).symm

end HopfAlgebra

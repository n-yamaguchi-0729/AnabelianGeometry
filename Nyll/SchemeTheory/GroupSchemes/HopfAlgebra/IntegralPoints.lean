/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.RingTheory.Bialgebra.Convolution
public import Nyll.SchemeTheory.FiniteEtale.Algebra.PointSpecialization

/-! # Integral points of integral bialgebras -/

@[expose] public section

noncomputable section

namespace SchemeTheory

universe u v

/-- A point of an integral affine bialgebra over the fraction field of an
integrally closed domain extends uniquely, respecting convolution. -/
def integralConvolutionPointEquiv
    (R A : Type u) (K : Type v) [CommRing R] [IsIntegrallyClosed R]
    [CommRing A] [Bialgebra R A] [Algebra.IsIntegral R A]
    [Field K] [Algebra R K] [IsFractionRing R K] :
    WithConv (A →ₐ[R] R) ≃* WithConv (A →ₐ[R] K) where
  toEquiv := (WithConv.equiv _).trans
    ((integralPointEquiv R R K A).trans (WithConv.equiv _).symm)
  map_mul' f g := by
    apply WithConv.ofConv_injective
    change (IsScalarTower.toAlgHom R R K).comp (f * g).ofConv =
      (WithConv.toConv ((IsScalarTower.toAlgHom R R K).comp f.ofConv) *
        WithConv.toConv ((IsScalarTower.toAlgHom R R K).comp g.ofConv)).ofConv
    exact AlgHom.comp_convMul_distrib (IsScalarTower.toAlgHom R R K) f g

end SchemeTheory

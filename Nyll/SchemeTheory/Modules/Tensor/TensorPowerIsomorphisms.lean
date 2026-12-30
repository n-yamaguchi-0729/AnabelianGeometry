/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.Modules.Tensor.TensorPowerComparison

/-! # Iterating a block of tensor factors -/

@[expose] public section

universe u

open CategoryTheory CategoryTheory.MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules

namespace AlgebraicCurves.Geometry.Sheaves.Proofs
namespace Scheme_Modules_nonempty_tensorPow_mul_iso.TensorPowMulSol

/-- Split off a terminal block by inverting the addition comparison. -/
noncomputable def tensorPowAdd {X : Scheme.{u}} (L : X.Modules) (a : ℕ) :
    (b : ℕ) → (L.tensorPow (a + b) ≅ L.tensorPow a ⊗ L.tensorPow b) :=
  fun b => (Scheme.Modules.tensorPowAdd L a b).symm

/-- The subsequence of multiples is formed by adjoining one whole block. -/
noncomputable def tensorPowMul {X : Scheme.{u}} (L : X.Modules) (a : ℕ) :
    (b : ℕ) → (L.tensorPow (a * b) ≅ (L.tensorPow a).tensorPow b) :=
  compareTensorPowers (fun b => L.tensorPow (a * b)) (L.tensorPow a).tensorPow
    (L.tensorPow a) (Iso.refl _) (fun b => tensorPowAdd L (a * b) a)
    (fun _ iso => whiskerRightIso iso (L.tensorPow a))

end Scheme_Modules_nonempty_tensorPow_mul_iso.TensorPowMulSol
end AlgebraicCurves.Geometry.Sheaves.Proofs

namespace AlgebraicGeometry.Scheme.Modules

open AlgebraicCurves.Geometry.Sheaves.Proofs.Scheme_Modules_nonempty_tensorPow_mul_iso in
theorem nonempty_tensorPow_mul_iso {X : Scheme.{u}} (L : X.Modules) (a b : ℕ) :
    Nonempty (L.tensorPow (a * b) ≅ (L.tensorPow a).tensorPow b) :=
  ⟨TensorPowMulSol.tensorPowMul L a b⟩

theorem nonempty_pullback_tensorPow_iso {X Y : Scheme.{u}} (f : X ⟶ Y) (L : Y.Modules) (n : ℕ) :
    Nonempty ((pullback f).obj (L.tensorPow n) ≅ ((pullback f).obj L).tensorPow n) :=
  ⟨pullbackTensorPowIso f L n⟩

end AlgebraicGeometry.Scheme.Modules

open _root_.PresheafOfModules.PullbackMonoidal in
attribute [-instance]
  AlgebraicGeometry.Scheme.Modules.preservesBinaryProducts_opensMap
  AlgebraicGeometry.Scheme.Modules.pullback_monoidal
  AlgebraicGeometry.Scheme.Modules.sheafify_isLocalization'
  AlgebraicGeometry.Scheme.Modules.preservesTerminal_opensMap
  AlgebraicGeometry.Scheme.Modules.pullback₀_monoidal
  AlgebraicGeometry.Scheme.Modules.preservesFiniteProducts_opensMap
  AlgebraicGeometry.Scheme.Modules.sheafifyPullback_lifting
  PresheafOfModules.PullbackMonoidal.pullback_monoidal
  isIso_δ
  PresheafOfModules.pushforward_laxMonoidal
  isIso_η
  PresheafOfModules.free_monoidal
  PresheafOfModules.restrictScalars_laxMonoidal
  isIso_δ_gS
  PresheafOfModules.pullback_oplaxMonoidal
  instPreservesColimitsOfSizeCompOppositeCommRingCatRingCatForget₂RingHomCarrierCarrierPb
  PresheafOfModules.pullback_monoidal'
attribute [-simp] PresheafOfModules.freeεIso_hom_app PresheafOfModules.freeμIso_hom_app

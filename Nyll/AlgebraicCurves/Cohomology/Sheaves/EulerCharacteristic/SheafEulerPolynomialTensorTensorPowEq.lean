/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Cohomology.Sheaves.Complexes.OModulePresheafTensorComparison
public import Nyll.AlgebraicCurves.Cohomology.Sheaves.EulerCharacteristic.OModulePresheafEulerChar
public import Nyll.SchemeTheory.Cohomology.Sheaves.ModuleSheafPresheaf
public import Nyll.SchemeTheory.Modules.Tensor.Monoidal
public import Nyll.SchemeTheory.Modules.Tensor.TensorPowers
public import Nyll.AlgebraicCurves.Cohomology.Sheaves.Complexes.OModulePresheafTensor
public import Nyll.SchemeTheory.Cohomology.Sheaves.OModulePresheafHom
public import Nyll.SchemeTheory.Modules.Tensor.TensorSections
public import Nyll.AlgebraicCurves.Geometry.Picard.Functor.Functor
public import Nyll.AlgebraicCurves.Cohomology.Sheaves.EulerCharacteristic.SheafEulerPolynomialTwistTensorPowEq
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Tensor.BijectiveLiftTensorSectionsBilinQuasicoherent
public import Nyll.AlgebraicCurves.Cohomology.Sheaves.Vanishing.AffHomH0EquivHSuccEquiv
public import Nyll.AlgebraicCurves.Cohomology.Sheaves.Coherent.QuasicoherentModules
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Tensor.InvertibleTensor

/-! # Tensor powers and Euler polynomials -/

public section

open CategoryTheory MonoidalCategory

universe u

namespace AlgebraicGeometry.OModulePresheaf

open Scheme.Modules (toOModulePresheaf)

theorem eulerChar_ofModules_tensor_eq {R : Type u} [CommRing R] {V : Scheme.{u}}
    (π : V ⟶ Spec (.of R)) [IsSeparated π] (K : V.OrderedAffineCover) (M N : V.Modules)
    (hM : (toOModulePresheaf π M).IsQuasicoherent) (hN : (toOModulePresheaf π N).IsQuasicoherent) :
    (toOModulePresheaf π (M ⊗ N)).eulerChar K = ((toOModulePresheaf π M).twist N).eulerChar K := by
  have e :=
    (TensorComparison.comparison π M N).toAffHom.nonempty_H0_equiv_and_HSucc_equiv_of_bijective
      (Scheme.Modules.bijective_lift_tensorSectionsBilin_of_isQuasicoherent π hM hN) K
  exact (((toOModulePresheaf π M).twist N).eulerChar_eq_of_cech_equiv K e.1 e.2).symm

theorem exists_polynomial_forall_eulerChar_tensor_tensorPow_eq
    {k : Type u} [Field k] {V : Scheme.{u}} (π : V ⟶ Spec (.of k)) [IsProper π]
    (K : V.OrderedAffineCover) (M : V.Modules)
    (hc : (toOModulePresheaf π M).IsCoherent) (hq : (toOModulePresheaf π
      M).IsQuasicoherent)
    (Y : TopologicalSpace.Closeds V) (hY : (toOModulePresheaf π M).SupportedIn Y)
    (d : ℕ) (hd : topologicalKrullDim Y ≤ d)
    (L : V.Modules)
    (hL : ∀ x : V, ∃ (U : V.Opens), x ∈ U ∧
      Nonempty ((Scheme.Modules.pullback U.ι).obj L ≅ SheafOfModules.unit U.toScheme.ringCatSheaf))
        :
    ∃ p : Polynomial ℚ, p.natDegree ≤ d ∧
      ∀ n : ℕ, ((toOModulePresheaf π (M ⊗ L.tensorPow n)).eulerChar K : ℚ) = p.eval (n : ℚ) := by
  have inv : Scheme.Modules.IsInvertible L := ⟨hL⟩
  have compare (n : ℕ) :
      (toOModulePresheaf π (M ⊗ L.tensorPow n)).eulerChar K =
        ((toOModulePresheaf π M).twist (L.tensorPow n)).eulerChar K :=
    eulerChar_ofModules_tensor_eq π K M _ hq
      (isQuasicoherent_ofModules_of_locallyTrivial π _ (inv.tensorPow n).exists_trivialization)
  simp_rw [compare]
  exact exists_polynomial_forall_eulerChar_twist_tensorPow_eq π K _ hc hq Y hY d hd L hL

end AlgebraicGeometry.OModulePresheaf

namespace AlgebraicCurves.Cohomology.Sheaves.Proofs
namespace OModulePresheaf_exists_polynomial_forall_eulerChar_tensor_tensorPow_eq.P2mChiSheaf

export AlgebraicGeometry.OModulePresheaf (eulerChar_ofModules_tensor_eq)

end OModulePresheaf_exists_polynomial_forall_eulerChar_tensor_tensorPow_eq.P2mChiSheaf
end AlgebraicCurves.Cohomology.Sheaves.Proofs

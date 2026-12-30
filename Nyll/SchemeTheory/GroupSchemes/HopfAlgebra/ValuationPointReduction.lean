/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.GroupSchemes.HopfAlgebra.Basic
public import Nyll.SchemeTheory.GroupSchemes.HopfAlgebra.BaseChangeStructure
public import Nyll.SchemeTheory.RingTheory.Henselian.FiniteFlatPointReduction
public import Nyll.ValuedFieldTheory.Ramification.InertiaSubgroup

/-!
# Reduction on points of finite flat group schemes

The reduction homomorphism is defined on geometric generic points by their
unique integral lifts. It is surjective and compatible with base change,
morphisms of group schemes, and the residue action of the decomposition group.
-/

@[expose] public section

noncomputable section

open WithConv SchemeTheory
open scoped TensorProduct

namespace HopfAlgebra

universe u

variable {R A Ω : Type u} [CommRing R] [Field Ω] (V : ValuationSubring Ω)
variable [Algebra R V] [Algebra R Ω] [IsScalarTower R V Ω]
variable [Algebra R (IsLocalRing.ResidueField V)] [IsScalarTower R V (IsLocalRing.ResidueField V)]
variable [CommRing A] [HopfAlgebra R A] [Module.Finite R A]

local notation "κ" => IsLocalRing.ResidueField V

/-- Reduction by evaluating the integral lift of a geometric generic point
on the special fibre. -/
def valuationPointReduction :
    WithConv (A →ₐ[R] Ω) →* WithConv (A →ₐ[R] κ) :=
  let E : WithConv (A →ₐ[R] V) ≃* WithConv (A →ₐ[R] Ω) :=
    { toEquiv := (WithConv.equiv _).trans
        ((integralPointEquiv R V Ω A).trans (WithConv.equiv _).symm)
      map_mul' := fun a b => map_mul (extendPoint (IsScalarTower.toAlgHom R V Ω)) a b }
  (extendPoint (IsScalarTower.toAlgHom R V κ)).comp E.symm.toMonoidHom

/-- The reduction is the residue of the integral lift on each coordinate. -/
theorem valuationPointReduction_apply (x : WithConv (A →ₐ[R] Ω)) (a : A) :
    valuationPointReduction V x a =
      IsLocalRing.residue V (integralPointLift R V Ω A x.ofConv a) := rfl

/-- Every geometric special point of a finite flat group scheme lifts to a
geometric generic point, including at levels divisible by the residue prime. -/
theorem valuationPointReduction_surjective [IsAlgClosed Ω] [Module.Flat R A] :
    Function.Surjective (valuationPointReduction (R := R) (A := A) V) := by
  intro z
  obtain ⟨x, hx⟩ := surjective_finiteFlat_valuationPointReduction_of_algebra R V A z.ofConv
  refine ⟨toConv (integralPointEquiv R V Ω A x), ?_⟩
  apply ofConv_injective
  change (IsScalarTower.toAlgHom R V κ).comp
    ((integralPointEquiv R V Ω A).symm (integralPointEquiv R V Ω A x)) = z.ofConv
  rw [Equiv.symm_apply_apply]
  exact hx

/-- Restricting along a morphism of integral models commutes with reduction.
In particular this applies to multiplication between torsion levels. -/
theorem valuationPointReduction_comp {B : Type u} [CommRing B] [HopfAlgebra R B]
    [Module.Finite R B] (q : B →ₐ[R] A) (x : WithConv (A →ₐ[R] Ω)) :
    valuationPointReduction V (toConv (x.ofConv.comp q)) =
      toConv ((valuationPointReduction V x).ofConv.comp q) := by
  apply ofConv_injective
  apply AlgHom.ext
  intro b
  change IsLocalRing.residue V (integralPointLift R V Ω B (x.ofConv.comp q) b) =
    IsLocalRing.residue V (integralPointLift R V Ω A x.ofConv (q b))
  rw [integralPointLift_naturality]
  rfl

/-- Passing to another coefficient ring in the valuation ring preserves the
actual specialization of points. -/
theorem valuationPointReduction_scalarExtension
    {S : Type u} [CommRing S] [Algebra R S] [Algebra S Ω] [Algebra S V] [Algebra S κ]
    [IsScalarTower R S Ω] [IsScalarTower S V Ω]
    [IsScalarTower R S κ] [IsScalarTower S V κ]
    (x : WithConv ((S ⊗[R] A) →ₐ[S] Ω)) :
    valuationPointReduction V (scalarExtensionPointsEquiv R S A Ω x) =
      scalarExtensionPointsEquiv R S A κ (valuationPointReduction V x) := by
  apply ofConv_injective
  apply AlgHom.ext
  intro a
  change IsLocalRing.residue V
      (integralPointLift R V Ω A (scalarExtensionPointsEquiv R S A Ω x).ofConv a) =
    IsLocalRing.residue V (integralPointLift S V Ω (S ⊗[R] A) x.ofConv (1 ⊗ₜ[R] a))
  apply congrArg (IsLocalRing.residue V)
  apply IsFractionRing.injective V Ω
  rw [integralPointLift_evaluation, integralPointLift_evaluation]
  rfl

variable (K : Type u) [Field K] [Algebra R K] [Algebra K Ω] [IsScalarTower R K Ω]

/-- The decomposition action on every reduced coordinate is the residue
action, so this comparison respects every Frobenius lift. -/
theorem valuationPointReduction_decomposition (d : V.decompositionSubgroup K)
    (x : WithConv (A →ₐ[R] Ω)) (a : A) :
    valuationPointReduction V
        (extendPoint ((d : Ω ≃ₐ[K] Ω).restrictScalars R).toAlgHom x) a =
      d • (valuationPointReduction V x a) := by
  rw [valuationPointReduction_apply, valuationPointReduction_apply,
    ← IsLocalRing.ResidueField.residue_smul]
  apply congrArg (IsLocalRing.residue V)
  apply IsFractionRing.injective V Ω
  rw [integralPointLift_evaluation]
  change (d : Ω ≃ₐ[K] Ω) (x a) =
    (d : Ω ≃ₐ[K] Ω) (algebraMap V Ω (integralPointLift R V Ω A x.ofConv a))
  rw [integralPointLift_evaluation]

/-- Inertia acts trivially after reduction on every finite level. -/
theorem valuationPointReduction_inertia (d : V.decompositionSubgroup K)
    (hd : d ∈ V.inertiaSubgroup K) (x : WithConv (A →ₐ[R] Ω)) :
    valuationPointReduction V (extendPoint ((d : Ω ≃ₐ[K] Ω).restrictScalars R).toAlgHom x) =
      valuationPointReduction V x := by
  apply ofConv_injective
  apply AlgHom.ext
  intro a
  rw [valuationPointReduction_decomposition]
  rw [ValuationSubring.inertiaSubgroup,
    MonoidHom.mem_ker] at hd
  exact DFunLike.congr_fun hd (valuationPointReduction V x a)

end HopfAlgebra

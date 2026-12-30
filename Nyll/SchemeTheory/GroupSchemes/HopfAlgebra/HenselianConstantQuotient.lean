/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.RingTheory.Henselian.HenselianOrthogonalIdempotents
public import Nyll.SchemeTheory.GroupSchemes.HopfAlgebra.BaseChangeStructure
public import Nyll.SchemeTheory.GroupSchemes.HopfAlgebra.FiniteGroupFunctions
public import Mathlib.LinearAlgebra.StdBasis
public import Mathlib.RingTheory.TensorProduct.Finite

/-! # Lifting constant Hopf algebra maps over a Henselian base -/

@[expose] public section

noncomputable section

namespace HopfAlgebra.HenselianConstantQuotient

universe u v w

open scoped TensorProduct FiniteGroupFunctions

private def ofCompleteOrthogonalIdempotents
    {R : Type u} {B : Type v} {G : Type w}
    [CommRing R] [CommRing B] [Algebra R B] [Fintype G]
    {e : G → B} (he : CompleteOrthogonalIdempotents e) : (G → R) →ₐ[R] B where
  __ := he.ringEquivOfComm.symm.toRingHom.comp
    (RingHom.pi fun g =>
      ((Pi.evalRingHom (fun h => (he.idem h).Corner) g).comp
        (he.ringEquivOfComm.toRingHom.comp (algebraMap R B))).comp
          (Pi.evalRingHom (fun _ : G => R) g))
  commutes' r := by
    apply he.ringEquivOfComm.injective
    change he.ringEquivOfComm (he.ringEquivOfComm.symm _) = _
    rw [he.ringEquivOfComm.apply_symm_apply]
    rfl

private theorem ofCompleteOrthogonalIdempotents_single
    {R : Type u} {B : Type v} {G : Type w}
    [CommRing R] [CommRing B] [Algebra R B] [Fintype G] [DecidableEq G]
    {e : G → B} (he : CompleteOrthogonalIdempotents e) (g : G) :
    ofCompleteOrthogonalIdempotents (R := R) he (Pi.single g 1) = e g := by
  apply he.ringEquivOfComm.injective
  change he.ringEquivOfComm (he.ringEquivOfComm.symm _) = _
  rw [he.ringEquivOfComm.apply_symm_apply]
  funext h
  apply Subtype.ext
  change e h * algebraMap R B ((Pi.single g (1 : R) : G → R) h) * e h = e h * e g * e h
  by_cases hEq : h = g
  · subst h
    simp only [Pi.single_eq_same, map_one, mul_one, (he.idem g).eq]
  · rw [Pi.single_eq_of_ne hEq, map_zero, mul_zero, zero_mul, he.ortho hEq, zero_mul]

private theorem algHom_ext_single
    {R : Type u} {B : Type v} {G : Type w}
    [CommRing R] [CommRing B] [Algebra R B] [Finite G] [DecidableEq G]
    {f g : (G → R) →ₐ[R] B} (h : ∀ i, f (Pi.single i 1) = g (Pi.single i 1)) : f = g := by
  let : Fintype G := Fintype.ofFinite G
  apply AlgHom.toLinearMap_injective
  apply (Pi.basisFun R G).ext
  intro i
  rw [Pi.basisFun_apply]
  exact h i

/-- Reduction to a Henselian quotient is bijective on maps from a finite
product of the coefficient ring. -/
theorem algHom_comp_henselianQuotient_bijective
    {R : Type u} {B : Type v} {G : Type w}
    [CommRing R] [CommRing B] [Algebra R B] [Algebra.IsIntegral R B] [Finite G]
    (I : Ideal R) [HenselianRing R I] :
    Function.Bijective (fun f : (G → R) →ₐ[R] B =>
      (Ideal.Quotient.mkₐ R (I.map (algebraMap R B))).comp f) := by
  classical
  let : Fintype G := Fintype.ofFinite G
  let J := I.map (algebraMap R B)
  have hsingle := CompleteOrthogonalIdempotents.single (fun _ : G => R)
  constructor
  · intro f g h
    apply algHom_ext_single
    intro i
    have hfi := (hsingle.idem i).map f
    have hgi := (hsingle.idem i).map g
    have hreduce := AlgHom.congr_fun h (Pi.single i 1)
    change Ideal.Quotient.mk J (f (Pi.single i 1)) =
      Ideal.Quotient.mk J (g (Pi.single i 1)) at hreduce
    exact congrArg Subtype.val ((Algebra.bijective_idempotents_quotient_of_henselian
      (B := B) I).injective (a₁ := ⟨_, hfi⟩) (a₂ := ⟨_, hgi⟩)
      (Subtype.ext hreduce))
  · intro f
    let e : G → B ⧸ I.map (algebraMap R B) := fun i => f (Pi.single i 1)
    have he : CompleteOrthogonalIdempotents e := hsingle.map f.toRingHom
    obtain ⟨e', he', hLift⟩ :=
      Algebra.exists_completeOrthogonalIdempotents_lift_of_isIntegral I e he
    refine ⟨ofCompleteOrthogonalIdempotents (R := R) he', algHom_ext_single ?_⟩
    intro i
    change Ideal.Quotient.mk J (ofCompleteOrthogonalIdempotents (R := R) he' (Pi.single i 1)) = e i
    rw [ofCompleteOrthogonalIdempotents_single]
    exact hLift i

/-- The same lifting property for the usual scalar extension of the target. -/
theorem algHom_comp_baseChange_bijective
    {R : Type u} {B : Type v} {G : Type w}
    [CommRing R] [CommRing B] [Algebra R B] [Algebra.IsIntegral R B] [Finite G]
    (I : Ideal R) [HenselianRing R I] :
    Function.Bijective (fun f : (G → R) →ₐ[R] B =>
      (Algebra.TensorProduct.includeRight : B →ₐ[R] (R ⧸ I) ⊗[R] B).comp f) := by
  let e := (Algebra.TensorProduct.quotIdealMapEquivQuotTensor B I).restrictScalars R
  have hq := algHom_comp_henselianQuotient_bijective (B := B) (G := G) I
  constructor
  · intro f g h
    apply hq.injective
    apply AlgHom.ext
    intro x
    exact e.injective (AlgHom.congr_fun h x)
  · intro g
    obtain ⟨f, hf⟩ := hq.surjective (e.symm.toAlgHom.comp g)
    refine ⟨f, AlgHom.ext fun x => ?_⟩
    calc
      (1 : R ⧸ I) ⊗ₜ[R] f x =
          e (Ideal.Quotient.mk (I.map (algebraMap R B)) (f x)) := rfl
      _ = e (e.symm (g x)) := congrArg e (AlgHom.congr_fun hf x)
      _ = g x := e.apply_symm_apply _

section Bialgebra

variable {R : Type u} [CommRing R] {G : Type u} [Fintype G]
  (I : Ideal R)

local notation "k" => R ⧸ I
local notation "Fᵣ" => G → R
local notation "Fₖ" => G → k

/-- Reduce every value of a function modulo the Henselian ideal. -/
def functionReduction : Fᵣ →ₐ[R] Fₖ :=
  AlgHom.pi fun x => (Algebra.ofId R k).comp (Pi.evalAlgHom R (fun _ : G => R) x)

private def functionTensorReduction : (Fᵣ ⊗[R] Fᵣ) →ₐ[R] (Fₖ ⊗[k] Fₖ) :=
  ((FiniteGroupFunctions.tensorCoeffs k G).symm.restrictScalars R).toAlgHom.comp
    ((AlgHom.pi fun y => (functionReduction I).comp
      (Pi.evalAlgHom R (fun _ : G => Fᵣ) y)).comp
      (FiniteGroupFunctions.tensorCoeffs R G).toAlgHom)

private theorem functionTensorReduction_coeff (z : Fᵣ ⊗[R] Fᵣ) (x y : G) :
    FiniteGroupFunctions.tensorCoeffs k G (functionTensorReduction I z) y x =
      algebraMap R k (FiniteGroupFunctions.tensorCoeffs R G z y x) := by
  change FiniteGroupFunctions.tensorCoeffs k G
    ((FiniteGroupFunctions.tensorCoeffs k G).symm _) y x = _
  rw [AlgEquiv.apply_symm_apply]
  rfl

private theorem functionTensorReduction_tmul (a b : Fᵣ) :
    functionTensorReduction I (a ⊗ₜ[R] b) =
      functionReduction I a ⊗ₜ[k] functionReduction I b := by
  apply (FiniteGroupFunctions.tensorCoeffs k G).injective
  funext y x
  rw [functionTensorReduction_coeff, FiniteGroupFunctions.tensorCoeffs_tmul,
    FiniteGroupFunctions.tensorCoeffs_tmul, map_mul]
  rfl

variable [Group G]

local instance constantFunctionsCoalgebraStruct (S : Type u) [CommRing S] :
    CoalgebraStruct S (G → S) := (FiniteGroupFunctions.instBialgebra S G).toCoalgebraStruct

private theorem functionTensorReduction_comul (a : Fᵣ) :
    functionTensorReduction I (Coalgebra.comul (R := R) a) =
      Coalgebra.comul (R := k) (functionReduction I a) := by
  apply (FiniteGroupFunctions.tensorCoeffs k G).injective
  funext y x
  rw [functionTensorReduction_coeff, FiniteGroupFunctions.tensorCoeffs_comul,
    FiniteGroupFunctions.tensorCoeffs_comul]
  rfl

/-- A bialgebra map from constant functions on the closed fiber lifts to the
original finite Hopf algebra. Both Hopf equations are checked after reduction. -/
theorem exists_bialgHom_lift_of_baseChange [HenselianRing R I]
    {B : Type u} [CommRing B] [HopfAlgebra R B] [Module.Finite R B]
    (g : Fₖ →ₐc[k] (k ⊗[R] B)) :
    ∃ f : Fᵣ →ₐc[R] B,
      ∀ x : Fᵣ, (1 : k) ⊗ₜ[R] f x = g (functionReduction I x) := by
  obtain ⟨f, hf⟩ := (algHom_comp_baseChange_bijective (B := B) (G := G) I).surjective
    ((g.toAlgHom.restrictScalars R).comp (functionReduction I))
  have hf_apply (x : Fᵣ) : (1 : k) ⊗ₜ[R] f x = g (functionReduction I x) :=
    AlgHom.congr_fun hf x
  let D := TensorProduct.AlgebraTensorModule.distribBaseChange R k B B
  have hTensor (z : Fᵣ ⊗[R] Fᵣ) :
      D ((1 : k) ⊗ₜ[R] (Algebra.TensorProduct.map f f) z) =
        (Algebra.TensorProduct.map g.toAlgHom g.toAlgHom) (functionTensorReduction I z) := by
    induction z using TensorProduct.inductionOn with
    | tmul a b =>
      rw [Algebra.TensorProduct.map_tmul,
        show D ((1 : k) ⊗ₜ[R] (f a ⊗ₜ[R] f b)) =
          ((1 : k) ⊗ₜ[R] f a) ⊗ₜ[k] ((1 : k) ⊗ₜ[R] f b) from rfl,
        hf_apply, hf_apply, functionTensorReduction_tmul, Algebra.TensorProduct.map_tmul]
      rfl
    | add z₁ z₂ h₁ h₂ => simp only [map_add, TensorProduct.tmul_add, h₁, h₂]
  have hε : (Bialgebra.counitAlgHom R B).comp f = Bialgebra.counitAlgHom R Fᵣ := by
    apply (algHom_comp_baseChange_bijective (B := R) (G := G) I).injective
    apply AlgHom.ext
    intro x
    apply (Algebra.TensorProduct.rid R k k).injective
    change Algebra.TensorProduct.rid R k k
      ((1 : k) ⊗ₜ[R] Coalgebra.counit (R := R) (f x)) =
        Algebra.TensorProduct.rid R k k ((1 : k) ⊗ₜ[R] Coalgebra.counit (R := R) x)
    rw [Algebra.TensorProduct.rid_tmul, Algebra.TensorProduct.rid_tmul,
      FiniteGroupFunctions.counit_apply]
    have hg := AlgHom.congr_fun (BialgHom.counitAlgHom_comp g) (functionReduction I x)
    change Coalgebra.counit (R := k) (g (functionReduction I x)) =
      Coalgebra.counit (R := k) (functionReduction I x) at hg
    rw [← hf_apply x, TensorProduct.counit_tmul, Bialgebra.counit_one,
      FiniteGroupFunctions.counit_apply] at hg
    have hright : algebraMap R k (x 1) = x 1 • (1 : k) := by
      rw [Algebra.smul_def, mul_one]
    exact hg.trans hright
  have hΔ : (Algebra.TensorProduct.map f f).comp (Bialgebra.comulAlgHom R Fᵣ) =
      (Bialgebra.comulAlgHom R B).comp f := by
    apply (algHom_comp_baseChange_bijective (B := B ⊗[R] B) (G := G) I).injective
    apply AlgHom.ext
    intro x
    apply D.injective
    change D ((1 : k) ⊗ₜ[R] (Algebra.TensorProduct.map f f) (Coalgebra.comul (R := R) x)) =
      D ((1 : k) ⊗ₜ[R] (Coalgebra.comul (R := R) (f x)))
    rw [hTensor, functionTensorReduction_comul, ← HopfAlgebra.comul_one_tmul, hf_apply]
    exact AlgHom.congr_fun (BialgHom.map_comp_comulAlgHom g) (functionReduction I x)
  exact ⟨BialgHom.ofAlgHom f hε hΔ, hf_apply⟩

end Bialgebra

end HopfAlgebra.HenselianConstantQuotient

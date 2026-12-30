/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Divisors.ConstantExtension.ConstantSemilinear
public import Nyll.AlgebraicCurves.Divisors.Semilinear.AlgAutSmulPlace

/-! # Extension of constants on the kernel of Picard degree -/

@[expose] public section

noncomputable section

namespace AlgebraicCurve

open SemilinearAut

variable {K K' F F' : Type*} [Field K] [Field K'] [Field F] [Field F']
    [Algebra K F] [Algebra K' F'] [Algebra F F']
    {σ : F ≃ₐ[K] F} {σ' : F' ≃ₐ[K'] F'}

theorem algebraMap_inv_apply_of_forall_algebraMap_apply
    (hσ : ∀ f : F, algebraMap F F' (σ f) = σ' (algebraMap F F' f)) (f : F) :
    algebraMap F F' (σ⁻¹ f) = σ'⁻¹ (algebraMap F F' f) :=
  (intertwines_constants_inv (g := ofAlgAut σ) (h := ofAlgAut σ')
    (fun x => (hσ x).symm) f).symm

variable [Algebra K K'] [Algebra K F'] [IsScalarTower K K' F'] [IsScalarTower K F F']
    [Algebra.IsIntegral F F']

theorem Place.restrictConstants_smul
    (hσ : ∀ f : F, algebraMap F F' (σ f) = σ' (algebraMap F F' f)) (w : Place K' F') :
    Place.restrictConstants F (K := K) (σ' • w) = σ • Place.restrictConstants F (K := K) w := by
  rw [← ofAlgAut_smul_place, ← ofAlgAut_smul_place]
  exact SemilinearAut.restrictConstants_smul (g := ofAlgAut σ) (h := ofAlgAut σ')
    (fun x => (hσ x).symm) w

omit [IsScalarTower K F F'] [Algebra.IsIntegral F F'] in
theorem Place.ramificationIndex_forgetConstants_smul
    (hσ : ∀ f : F, algebraMap F F' (σ f) = σ' (algebraMap F F' f)) (w : Place K' F') :
    Place.ramificationIndex (F := F) (Place.forgetConstants (K := K) (σ' • w)) =
      Place.ramificationIndex (F := F) (Place.forgetConstants (K := K) w) := by
  rw [← ofAlgAut_smul_place]
  exact ramificationIndex_constants_smul (g := ofAlgAut σ) (h := ofAlgAut σ')
    (fun x => (hσ x).symm) w

theorem Divisor.ofAlgAut_action (u : F ≃ₐ[K] F) (D : Divisor K F) :
    ofAlgAut u • D = u • D := by
  apply Finsupp.ext
  intro v
  obtain ⟨w, rfl⟩ := MulAction.surjective u v
  change (ofAlgAut u • D) (u • w) = _
  rw [Divisor.smul_apply_smul, ← ofAlgAut_smul_place, divisor_smul_apply_smul]

variable [HasPrincipalDivisors K' F']

theorem Divisor.pullbackConstants_smul
    (hσ : ∀ f : F, algebraMap F F' (σ f) = σ' (algebraMap F F' f)) (D : Divisor K F) :
    Divisor.pullbackConstants K' F' (σ • D) = σ' • Divisor.pullbackConstants K' F' D := by
  rw [← Divisor.ofAlgAut_action, ← Divisor.ofAlgAut_action]
  exact SemilinearAut.pullbackConstants_smul (g := ofAlgAut σ) (h := ofAlgAut σ')
    (fun x => (hσ x).symm) D

namespace Pic0

variable [ConstantFieldDegreeFormula K K' F F']

variable (K K' F F') in
/-- Extension of degree-zero divisors under a change of constants. -/
def degZeroBaseChangeHom :
    Divisor.degZero (K := K) (F := F) →+ Divisor.degZero (K := K') (F := F') where
  toFun D := ⟨Divisor.pullbackConstants K' F' D.val,
    Divisor.pullbackConstants_mem_degZero D.property⟩
  map_zero' := Subtype.ext (map_zero (Divisor.pullbackConstants K' F'))
  map_add' D E := Subtype.ext (map_add (Divisor.pullbackConstants K' F') D.val E.val)

variable (K K' F F') in
/-- Base change on degree-zero classes with values in the degree kernel. -/
def constantsToKernel : Pic0 K F →+ (H1Gm.degree K' F').ker :=
  ((Pic.baseChange K K' F F').comp (H1Gm.ofPic0 K F)).codRestrict
    (H1Gm.degree K' F').ker fun x => by
      obtain ⟨D, rfl⟩ := mk_surjective x
      exact H1Gm.degree_ofPic0 K' F' (mk (degZeroBaseChangeHom K K' F F' D))

variable (K K' F F') in
/-- Restrict the full Picard map to the kernel of the target degree. -/
def baseChange : Pic0 K F →+ Pic0 K' F' :=
  (H1Gm.ofPic0Equiv K' F').symm.toAddMonoidHom.comp (constantsToKernel K K' F F')

theorem ofPic0_baseChange (x : Pic0 K F) :
    H1Gm.ofPic0 K' F' (baseChange K K' F F' x) =
      Pic.baseChange K K' F F' (H1Gm.ofPic0 K F x) :=
  congrArg Subtype.val ((H1Gm.ofPic0Equiv K' F').apply_symm_apply
    (constantsToKernel K K' F F' x))

@[simp] theorem baseChange_mk (D : Divisor.degZero (K := K) (F := F)) :
    baseChange K K' F F' (mk D) =
      mk ⟨Divisor.pullbackConstants K' F' (D : Divisor K F),
        Divisor.pullbackConstants_mem_degZero D.property⟩ :=
  H1Gm.ofPic0_injective K' F' (ofPic0_baseChange (mk D))

theorem baseChange_smul
    (hσ : ∀ f : F, algebraMap F F' (σ f) = σ' (algebraMap F F' f)) (x : Pic0 K F) :
    baseChange K K' F F' (σ • x) = σ' • baseChange K K' F F' x := by
  refine Quotient.inductionOn x fun D => ?_
  change baseChange K K' F F' (mk (Pic0.degZeroSMulHom σ D)) = σ' • baseChange K K' F F' (mk D)
  rw [baseChange_mk, baseChange_mk, Pic0.smul_mk]
  exact congrArg mk (Subtype.ext (Divisor.pullbackConstants_smul hσ D.val))

end Pic0

end AlgebraicCurve

end

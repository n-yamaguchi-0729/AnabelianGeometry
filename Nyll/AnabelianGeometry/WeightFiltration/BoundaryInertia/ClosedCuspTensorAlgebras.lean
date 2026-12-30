/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Models.Ramification.ClosedCuspValuationLocalization
public import Nyll.AnabelianGeometry.CuspidalInertia.ConstantLocalTensorFraction

/-! # The actual coefficient algebras at a constant-extended cusp -/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AnabelianGeometry.CuspidalInertia
open scoped TensorProduct

namespace AlgebraicCurve.CurveModel

universe u

/-- Prime localization gives the chosen valuation ring its actual algebra
over the original stalk tensor. This algebra extends to the geometric
function field and its inclusion restricts to the original scheme stalk map. -/
theorem exists_closedCuspTensorAlgebras
    {k κ L : Type u} [Field k] [Field κ] [Field L] [Algebra k κ] [Algebra κ L]
    [Algebra.IsAlgebraic k κ]
    {C : Scheme.{u}} [IsIntegral C] (c : C ⟶ Spec (.of k)) [GeometricallyIntegral c]
    (M : CurveModel κ L)
    (e : M.C ≅ pullback c (Spec.map (CommRingCat.ofHom (algebraMap k κ))))
    (x : closedPoints M.C) :
    let b := Spec.map (CommRingCat.ofHom (algebraMap k κ))
    let d := pullback.fst c b
    let z := e.hom x.val
    let y := d z
    let A := C.presheaf.stalk y
    let : Algebra k A := NeronModelInfra.stalkAlgebra c y
    let B := A ⊗[k] κ
    let V := M.stalkValuationEquiv x
    let R := (M.placeOfPoint x).toValuationSubring
    let π := e.hom ≫ d
    ∃ (P : Ideal B) (_ : P.IsMaximal) (cBR : Algebra B R),
      let _ : Algebra B R := cBR
      let : Algebra B L := ((algebraMap R L).comp (algebraMap B R)).toAlgebra
      P.under A = IsLocalRing.maximalIdeal A ∧
      IsLocalization.AtPrime R P ∧ IsScalarTower B R L ∧ IsFractionRing B L ∧
      ∀ a : A, V.symm (algebraMap B R (algebraMap A B a)) = (π.stalkMap x.val).hom a := by
  intro b d z y A kA B V R π
  obtain ⟨P, hP, ψ, hPover, hcoef⟩ :=
    M.exists_stalkValuationEquiv_constantPullbackLocalization c e x
  change Ideal B at P
  have : P.IsMaximal := hP
  let T := Localization.AtPrime P
  let ψ' : R ≃+* T := ψ
  let f : B →+* R := ψ'.symm.toRingHom.comp (algebraMap B T)
  let aBR : Algebra B R := f.toAlgebra
  let : Algebra B R := aBR
  let : Algebra B L := ((algebraMap R L).comp (algebraMap B R)).toAlgebra
  let E : T ≃ₐ[B] R := AlgEquiv.ofCommutes ψ'.symm (fun _ => rfl)
  have : IsLocalization P.primeCompl T := inferInstance
  have hloc : IsLocalization.AtPrime R P :=
    IsLocalization.isLocalization_of_algEquiv P.primeCompl E
  have htower : IsScalarTower B R L := IsScalarTower.of_algebraMap_eq' rfl
  have : IsDomain B := constantTensor_stalk_isDomain (κ := κ) c y
  have hfrac : IsFractionRing B L := isFractionRing_of_localized_constantTensor (R := R) P
  refine ⟨P, hP, aBR, hPover, hloc, htower, hfrac, ?_⟩
  intro a
  have ha : ψ' (V ((π.stalkMap x.val).hom a)) = algebraMap B T (a ⊗ₜ[k] 1) := hcoef a
  apply V.injective
  apply ψ'.injective
  calc
    ψ' (V (V.symm (algebraMap B R (algebraMap A B a)))) =
        ψ' (algebraMap B R (algebraMap A B a)) :=
      congrArg ψ' (V.apply_symm_apply _)
    _ = algebraMap B T (a ⊗ₜ[k] 1) := ψ'.apply_symm_apply _
    _ = ψ' (V ((π.stalkMap x.val).hom a)) := ha.symm

end AlgebraicCurve.CurveModel

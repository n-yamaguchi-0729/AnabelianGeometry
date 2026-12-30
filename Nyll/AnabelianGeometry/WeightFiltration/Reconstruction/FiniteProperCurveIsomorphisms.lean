/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.ProperAutomorphismFiniteOrder
public import Nyll.JacobianVarieties.Kummer.ProperCurveH1Faithfulness
public import Nyll.ValuedFieldTheory.LocalField.Analytic.FinitePadicRepresentation

/-!
# Finiteness of proper curve isomorphisms

In genus at least two every automorphism has finite order. The action on
integral 3-adic cohomology is faithful by scalar extension. Congruence
modulo three therefore distinguishes all the automorphisms.
-/

public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.SmoothProperCurve AlgebraicCurve
open EtaleCohomology.Classical

namespace AnabelianGeometry.WeightFiltration

universe u

variable {K : Type u} [Field K] [IsAlgClosed K] [CharZero K]

/-- The automorphisms over the coefficient field of a smooth proper curve of
genus at least two form a finite set. -/
theorem finite_properCurveAut_of_two_le_genusFF
    {F : Type u} [Field F] [Algebra K F] [IsCurveOver K F]
    (M : CurveModel K F) (hg : 2 ≤ genusFF K F) :
    Finite {E : M.C ≅ M.C // E.hom ≫ M.toBase = M.toBase} := by
  have h₃ : IsUnit ((3 : ℕ) : K) :=
    isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (by decide : (3 : ℕ) ≠ 0))
  let S := {E : M.C ≅ M.C // E.hom ≫ M.toBase = M.toBase}
  let H := ellAdicCohomology M.C 3 1
  have : Module.Free ℤ_[3] H := (M.finite_free_ellAdicH1 3 h₃).1
  have : Module.Finite ℤ_[3] H := (M.finite_free_ellAdicH1 3 h₃).2
  let ρ : S → Module.End ℤ_[3] H := fun E => ellAdicCohomologyPullback 3 E.val.hom 1
  let σ : S → Module.End ℤ_[3] H := fun E => ellAdicCohomologyPullback 3 E.val.inv 1
  have hbase (E D : S) : (E.val.hom ≫ D.val.inv) ≫ M.toBase = M.toBase := by
    have hD : D.val.inv ≫ M.toBase = M.toBase := by
      calc
        _ = D.val.inv ≫ D.val.hom ≫ M.toBase := by rw [D.property]
        _ = M.toBase := D.val.inv_hom_id_assoc _
    rw [Category.assoc, hD, E.property]
  have hcomp (E D : S) :
      ρ E * σ D = ellAdicCohomologyPullback 3 (E.val.hom ≫ D.val.inv) 1 :=
    (ellAdicCohomologyPullback_comp_end 3 E.val.hom D.val.inv 1).symm
  apply AbFaithfulness.finite_of_isOfFinOrder_end_quotients (by decide : 3 ≠ 2) ρ σ
  · intro E
    rw [hcomp, E.val.hom_inv_id, ellAdicCohomologyPullback_id]
  · intro E D
    let v := Aut.of (E.val ≪≫ D.val.symm)
    obtain ⟨n, hn, hpow⟩ :=
      (isOfFinOrder_of_two_le_genusFF M hg v (hbase E D)).exists_pow_eq_one
    apply isOfFinOrder_iff_pow_eq_one.mpr
    refine ⟨n, hn, ?_⟩
    rw [hcomp, ellAdicCohomologyPullback_pow]
    change ellAdicCohomologyPullback 3 ((Aut.toEnd v) ^ n).asHom 1 = 1
    rw [← map_pow, hpow, map_one, End.one_asHom, ellAdicCohomologyPullback_id]
  · intro E D he
    rw [hcomp] at he
    have hQ : rationalEllAdicCohomologyPullback 3 (E.val.hom ≫ D.val.inv) 1 = 1 := by
      change (ellAdicCohomologyPullback 3 (E.val.hom ≫ D.val.inv) 1).baseChange ℚ_[3] = 1
      rw [he]
      exact LinearMap.baseChange_one (R := ℤ_[3]) (M := H)
    have hid := M.endomorphism_eq_id_of_rationalH1Pullback_eq_one 3 h₃ hg _ (hbase E D) hQ
    apply Subtype.ext
    apply Iso.ext
    apply (cancel_mono D.val.inv).mp
    exact hid.trans D.val.hom_inv_id.symm

/-- Finiteness of coefficient-linear isomorphisms with a proper curve of
genus at least two. The other scheme need not be marked or even a curve. -/
theorem finite_properCurveIso_of_two_le_geometricGenus
    {X Y : Scheme.{u}} [IsIntegral X]
    (c : X ⟶ Spec (.of K)) (d : Y ⟶ Spec (.of K))
    [IsProper c] [SmoothOfRelativeDimension 1 c] [GeometricallyIntegral c]
    (hg : 2 ≤ geometricGenus K c) :
    Finite {E : Y ≅ X // E.hom ≫ c = d} := by
  let : Algebra K X.functionField := (baseToFunctionField c).toAlgebra
  have : IsCurveOver K X.functionField := (literalCurveModel_functionField_properties c).1
  have hgen : 2 ≤ genusFF K X.functionField := by
    rw [← geometricGenus_eq_nativeFunctionField K c]
    exact hg
  let S := {E : Y ≅ X // E.hom ≫ c = d}
  let T := {E : X ≅ X // E.hom ≫ c = c}
  have : Finite T := finite_properCurveAut_of_two_le_genusFF (literalCurveModel c) hgen
  rcases isEmpty_or_nonempty S with h | hA
  · exact Finite.of_injective (fun _ : S => ()) (fun a _ _ => (h.false a).elim)
  obtain ⟨A⟩ := hA
  let f : S → T := fun E => ⟨A.val.symm ≪≫ E.val, by
    change (A.val.inv ≫ E.val.hom) ≫ c = c
    rw [Category.assoc, E.property]
    exact (congrArg (fun f => A.val.inv ≫ f) A.property.symm).trans
      (A.val.inv_hom_id_assoc _)⟩
  refine Finite.of_injective f fun E D he => ?_
  apply Subtype.ext
  apply Iso.ext
  apply (cancel_epi A.val.inv).mp
  exact congrArg (fun v : T => v.val.hom) he

end AnabelianGeometry.WeightFiltration

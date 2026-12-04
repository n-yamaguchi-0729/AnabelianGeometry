/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.GeometricFiber.CoefficientBaseChangeIso
public import Nyll.SchemeTheory.FunctionFields.SemilinearCoefficients
public import Nyll.SchemeTheory.FunctionFields.OpenImmersion
public import Nyll.AlgebraicCurves.Places.Restriction.EquivComapEqOrdEqDegEq

/-! # Coefficient automorphisms on the function field and its places -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory Limits

namespace AlgebraicGeometry.FiniteEtale

open AlgebraicCurve

section CoefficientPlaces

variable (k E : Type u) [Field k] [Field E] [Algebra k E]
  {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) (σ : Gal(E/k))
  [IsIntegral (Limits.pullback (Spec.algebraMap k E) f)]

local notation "Y" => Limits.pullback (Spec.algebraMap k E) f

/-- Pullback on the actual function field by the literal coefficient deck
isomorphism. No alternate field presentation is introduced. -/
noncomputable def coefficientBaseChangeFunctionFieldEquiv :
    (Y).functionField ≃+* (Y).functionField :=
  (coefficientBaseChangeIso k E f σ).hom.functionFieldRingEquivOfIsOpenImmersion

/-- The coefficient deck acts on the literal structural coefficients by
the supplied finite or infinite coefficient automorphism. -/
theorem coefficientBaseChangeFunctionFieldEquiv_coefficients
    (q : (Y) ⟶ Spec (.of E))
    (hq : q = Limits.pullback.fst (Spec.algebraMap k E) f) :
    let _ : Algebra E (Y).functionField := (baseToFunctionField q).toAlgebra
    ∀ a : E, coefficientBaseChangeFunctionFieldEquiv k E f σ
        (algebraMap E (Y).functionField a) = algebraMap E (Y).functionField (σ a) := by
  intro coefficient a
  let θ := coefficientBaseChangeIso k E f σ
  have hθ : θ.hom ≫ q = q ≫ Spec.map (CommRingCat.ofHom σ.toRingHom) := by
    rw [hq]
    exact coefficientBaseChangeIso_hom_fst k E f σ
  exact RingHom.congr_fun (functionFieldMap_semilinear_coefficients q q θ.hom
    (Scheme.Hom.denseRange_of_isOpenImmersion θ.hom) σ.toRingHom hθ) a

/-- The forward action of the literal coefficient scheme map on places.
Its valuation-ring formula uses pullback of functions; hence its underlying
field equivalence is the inverse of that pullback. -/
noncomputable def coefficientBaseChangePlaceEquiv
    (q : (Y) ⟶ Spec (.of E))
    (hq : q = Limits.pullback.fst (Spec.algebraMap k E) f) :
    let _ : Algebra E (Y).functionField := (baseToFunctionField q).toAlgebra
    Place E (Y).functionField ≃ Place E (Y).functionField := by
  intro coefficient
  let A := coefficientBaseChangeFunctionFieldEquiv k E f σ
  have hA (a : E) : A.symm (algebraMap E (Y).functionField a) =
      algebraMap E (Y).functionField (σ.symm a) := by
    apply A.injective
    rw [A.apply_symm_apply,
      coefficientBaseChangeFunctionFieldEquiv_coefficients k E f σ q hq,
      σ.apply_symm_apply]
  exact (Place.exists_equiv_comap_eq_and_ord_eq_and_deg_eq_of_ringEquiv
    σ.symm.toRingEquiv A.symm hA).choose

/-- The actual forward coefficient action is computed by the same
literal function-field pullback on every valuation ring. -/
theorem coefficientBaseChangePlaceEquiv_toValuationSubring
    (q : (Y) ⟶ Spec (.of E))
    (hq : q = Limits.pullback.fst (Spec.algebraMap k E) f) :
    let _ : Algebra E (Y).functionField := (baseToFunctionField q).toAlgebra
    ∀ W : Place E (Y).functionField,
      (coefficientBaseChangePlaceEquiv k E f σ q hq W).toValuationSubring =
        W.toValuationSubring.comap
          (coefficientBaseChangeFunctionFieldEquiv k E f σ).toRingHom := by
  intro coefficient W
  exact (Place.exists_equiv_comap_eq_and_ord_eq_and_deg_eq_of_ringEquiv
    σ.symm.toRingEquiv (coefficientBaseChangeFunctionFieldEquiv k E f σ).symm
      (fun a => by
        apply (coefficientBaseChangeFunctionFieldEquiv k E f σ).injective
        rw [RingEquiv.apply_symm_apply,
          coefficientBaseChangeFunctionFieldEquiv_coefficients k E f σ q hq]
        exact congrArg (algebraMap E (Y).functionField)
          (σ.apply_symm_apply a).symm)).choose_spec.1 W

end CoefficientPlaces

end AlgebraicGeometry.FiniteEtale

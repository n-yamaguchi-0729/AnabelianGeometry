/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ValuedFieldTheory.Valuation.Completion.DiscreteRingEquiv
public import Nyll.ValuedFieldTheory.Valuation.Completion.HenselianSeparableTensorField
public import Nyll.ValuedFieldTheory.Valuation.Completion.HenselianDVRFractionAction
public import Nyll.EtaleFundamentalGroups.StrictHenselian.EquivariantCommonField

/-! # A common field for the actual Henselian completion -/

@[expose] public section

noncomputable section

open scoped TensorProduct

namespace ValuationTheory.DiscreteValuationField

universe u v w

variable (R : Type u) (K : Type v)
  [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [Field K] [Algebra R K] [IsFractionRing R K]

/-- The original automorphism of the Henselian local ring and the original
separable extension act on a common field over the actual valued completion. -/
theorem exists_equivariant_completionField_of_henselianDVR
    [HenselianRing R (IsLocalRing.maximalIdeal R)]
    (L : Type w) [Field L] [Algebra K L] [Algebra R L] [IsScalarTower R K L]
    [Algebra.IsSeparable K L] (e : R ≃+* R) (σ : L ≃+* L)
    (hσ : σ.toRingHom.comp (algebraMap R L) = (algebraMap R L).comp e.toRingHom) :
    let V := henselianDVFOfFractionRing R K
    let ρ : K ≃+* K := IsFractionRing.ringEquivOfRingEquiv e
    let τ := DVF.completionRingEquiv V.toDVF V.toDVF ρ
      (dvr_fractionRingEquiv_isEquiv R K e)
    ∃ (E : Type (max v w)) (_ : Field E) (_ : IsAlgClosed E)
      (f : V.valuation.Completion →+* E) (g : L →+* E) (a : E ≃+* E),
      f.comp (algebraMap K V.valuation.Completion) = g.comp (algebraMap K L) ∧
      a.toRingHom.comp f = f.comp τ.toRingHom ∧
      a.toRingHom.comp g = g.comp σ.toRingHom := by
  intro V ρ τ
  have hτ : τ.toRingHom.comp (algebraMap K V.valuation.Completion) =
      (algebraMap K V.valuation.Completion).comp ρ.toRingHom := by
    apply RingHom.ext
    intro x
    exact DVF.completionRingEquiv_algebraMap V.toDVF V.toDVF ρ
      (dvr_fractionRingEquiv_isEquiv R K e) x
  have he : σ.toRingHom.comp (algebraMap K L) =
      (algebraMap K L).comp ρ.toRingHom := by
    apply IsFractionRing.ringHom_ext (A := R)
    intro t
    change σ (algebraMap K L (algebraMap R K t)) =
      algebraMap K L (ρ (algebraMap R K t))
    rw [IsFractionRing.ringEquivOfRingEquiv_algebraMap, ← IsScalarTower.algebraMap_apply,
      ← IsScalarTower.algebraMap_apply]
    exact RingHom.congr_fun hσ t
  let : Field (V.valuation.Completion ⊗[K] L) :=
    (V.completionTensor_isField_of_isSeparable L).toField
  exact EtaleFundamentalGroups.StrictHenselian.exists_equivariantAlgebraicallyClosedFieldSquare
    ρ τ σ hτ he

end ValuationTheory.DiscreteValuationField

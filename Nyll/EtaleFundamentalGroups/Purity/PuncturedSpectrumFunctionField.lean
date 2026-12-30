/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.Purity.PuncturedSpectrum

/-!
# Function field of a punctured local spectrum

The canonical open immersion identifies the function field of a
positive-dimensional local domain with that of its punctured spectrum.  In
particular, the latter is a fraction field of the original local domain.
-/

@[expose] public section

noncomputable section

open CategoryTheory TopologicalSpace

namespace AlgebraicGeometry.FiniteEtale

universe u

variable (R : Type u) [CommRing R] [IsDomain R] [IsLocalRing R]

/-- The function fields of a positive-dimensional local domain and its
punctured spectrum are canonically equivalent. -/
noncomputable def puncturedSpectrumFunctionFieldRingEquivOfPositiveDimension
    (hpos : (1 : WithBot ℕ∞) ≤ ringKrullDim R) :
    let X := Spec (.of R)
    let U := Scheme.puncturedSpectrum R
    let j : U ⟶ X := Scheme.puncturedSpectrumInclusion R
    let : Nonempty U :=
      Scheme.puncturedSpectrum_nonempty_of_one_le_ringKrullDim R hpos
    let : IsIntegral X := inferInstance
    let : IsIntegral U := isIntegral_of_isOpenImmersion j
    X.functionField ≃+* U.functionField := by
  intro X U j hU hIntegralX hIntegralU
  let h : j (genericPoint U) = genericPoint X :=
    genericPoint_eq_of_isOpenImmersion j
  let e : X.functionField ≅ U.functionField :=
    X.presheaf.stalkCongr (.of_eq h.symm) ≪≫
      asIso (j.stalkMap (genericPoint U))
  exact e.commRingCatIsoToRingEquiv

/-- The function-field equivalence induced by the punctured open immersion
intertwines germs of global sections. -/
theorem puncturedSpectrumFunctionFieldRingEquiv_apply_germ
    (hpos : (1 : WithBot ℕ∞) ≤ ringKrullDim R)
    (r : Γ(Spec (.of R), ⊤)) :
    let X := Spec (.of R)
    let U := Scheme.puncturedSpectrum R
    let j : U ⟶ X := Scheme.puncturedSpectrumInclusion R
    let : Nonempty U :=
      Scheme.puncturedSpectrum_nonempty_of_one_le_ringKrullDim R hpos
    let : IsIntegral U := isIntegral_of_isOpenImmersion j
    let : Nonempty (⊤ : X.Opens) :=
      ⟨⟨genericPoint X, by trivial⟩⟩
    let : Algebra R X.functionField :=
      AlgebraicGeometry.instAlgebraCarrierFunctionFieldSpec (.of R)
    let : Nonempty (⊤ : U.Opens) :=
      ⟨⟨genericPoint U, by trivial⟩⟩
    puncturedSpectrumFunctionFieldRingEquivOfPositiveDimension R hpos
        (X.germToFunctionField ⊤ r) =
      U.germToFunctionField ⊤ (j.appTop r) := by
  intro X U j hU hInt hXtop hAlg hUtop
  let hgen : j (genericPoint U) = genericPoint X :=
    genericPoint_eq_of_isOpenImmersion j
  change j.stalkMap (genericPoint U)
      ((X.presheaf.stalkCongr (.of_eq hgen.symm)).hom
        (X.germToFunctionField ⊤ r)) =
    U.germToFunctionField ⊤ (j.appTop r)
  simp only [TopCat.Presheaf.stalkCongr_hom]
  have htransport :
      X.presheaf.stalkSpecializes
          (Inseparable.of_eq hgen.symm).ge
          (X.presheaf.germ ⊤ (genericPoint X) (by trivial) r) =
        X.presheaf.germ ⊤ (j (genericPoint U)) (by trivial) r := by
    exact DFunLike.congr_fun
      (CommRingCat.hom_ext_iff.mp
        (X.presheaf.germ_stalkSpecializes
          (show genericPoint X ∈ (⊤ : X.Opens) by trivial)
          (Inseparable.of_eq hgen.symm).ge)) r
  rw [htransport]
  exact j.germ_stalkMap_apply (⊤ : X.Opens) (genericPoint U)
    (by trivial) r

omit [IsLocalRing R] in
/-- The literal fraction-field algebra on an affine spectrum is the germ of
global sections, after the standard global-sections equivalence. -/
theorem specFunctionField_algebraMap_ΓSpecIso_hom
    (r : Γ(Spec (.of R), ⊤)) :
    let X := Spec (.of R)
    let : Nonempty (⊤ : X.Opens) :=
      ⟨⟨genericPoint X, by trivial⟩⟩
    let : Algebra R X.functionField :=
      AlgebraicGeometry.instAlgebraCarrierFunctionFieldSpec (.of R)
    algebraMap R X.functionField ((Scheme.ΓSpecIso (.of R)).hom r) =
      X.germToFunctionField ⊤ r := by
  intro X hXtop hAlg
  exact congrArg (fun s ↦
    X.presheaf.germ ⊤ (genericPoint X) (by trivial) s)
      (Iso.hom_inv_id_apply (Scheme.ΓSpecIso (.of R)) r)

/-- The algebra structure on the punctured-spectrum function field induced
from the local domain through the canonical open immersion. -/
@[reducible] noncomputable def
    puncturedSpectrumFunctionFieldAlgebraOfPositiveDimension
    (hpos : (1 : WithBot ℕ∞) ≤ ringKrullDim R) :
    let X := Spec (.of R)
    let U := Scheme.puncturedSpectrum R
    let : Nonempty U :=
      Scheme.puncturedSpectrum_nonempty_of_one_le_ringKrullDim R hpos
    let : IsIntegral U :=
      isIntegral_of_isOpenImmersion (Scheme.puncturedSpectrumInclusion R)
    let : Algebra R X.functionField :=
      AlgebraicGeometry.instAlgebraCarrierFunctionFieldSpec (.of R)
    Algebra R U.functionField := by
  intro X U hU hIntegralU algebraR_X
  exact
    ((puncturedSpectrumFunctionFieldRingEquivOfPositiveDimension R hpos).toRingHom.comp
      (algebraMap R X.functionField)).toAlgebra

/-- The function field of the punctured spectrum is a fraction field of the
positive-dimensional local domain. -/
theorem puncturedSpectrumFunctionField_isFractionRing_of_positiveDimension
    (hpos : (1 : WithBot ℕ∞) ≤ ringKrullDim R) :
    let X := Spec (.of R)
    let U := Scheme.puncturedSpectrum R
    let : Nonempty U :=
      Scheme.puncturedSpectrum_nonempty_of_one_le_ringKrullDim R hpos
    let : IsIntegral U :=
      isIntegral_of_isOpenImmersion (Scheme.puncturedSpectrumInclusion R)
    let : Algebra R X.functionField :=
      AlgebraicGeometry.instAlgebraCarrierFunctionFieldSpec (.of R)
    let : Algebra R U.functionField :=
      puncturedSpectrumFunctionFieldAlgebraOfPositiveDimension R hpos
    IsFractionRing R U.functionField := by
  intro X U hU hIntegralU algebraR_X algebraR_U
  let : IsFractionRing R X.functionField :=
    AlgebraicGeometry.functionField_isFractionRing_of_affine (.of R)
  let e : X.functionField ≃ₐ[R] U.functionField :=
    AlgEquiv.ofCommutes (puncturedSpectrumFunctionFieldRingEquivOfPositiveDimension R hpos)
      fun _ ↦ rfl
  exact IsFractionRing.of_algEquiv e

end AlgebraicGeometry.FiniteEtale

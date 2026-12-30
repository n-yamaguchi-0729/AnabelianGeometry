/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.FixedCompletedValuationModel
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.HenselianCompletedResidueLabels
public import Mathlib.FieldTheory.Perfect
public import StacksFrontier.RingTheory.Valuation.StrictlyHenselian

/-! # Fixed completed coefficient actions and their actual henselian labels -/

public section

noncomputable section

open IsLocalRing ValuationTheory.DiscreteValuationField
open RamificationTheory.HilbertRamification.ValuationSubring

namespace AnabelianGeometry.WeightFiltration

/-- The same completed valuation, coefficient embedding, and residue labels
work for every automorphism of the original algebraic closure over a
henselian DVR with perfect residue field. -/
theorem exists_henselianFixedCompletedCoefficientActions
    {F K Γ : Type} [Field F] [CharZero F] [Field K] [Algebra F K]
    [IsAlgClosed K] [Algebra.IsAlgebraic F K] [IsGalois F K]
    [LinearOrderedCommGroupWithZero Γ]
    (v : Valuation F (WithZero (Multiplicative ℤ))) [v.IsRankOneDiscrete]
    (w : Valuation K Γ) [v.HasExtension w]
    [HenselianRing v.valuationSubring (maximalIdeal v.valuationSubring)]
    [PerfectField (ResidueField v.valuationSubring)] :
    let A := v.valuationSubring
    let k := ResidueField A
    let V := w.valuationSubring
    ∃ (E : Type) (_ : Field E) (C : CompleteDVF.{0, 0} E)
      (i : A →+* C.valuationSubring) (_ : IsLocalHom i) (b : F →+* E)
      (r : ResidueField C.valuationSubring ≃+* ResidueField V),
      let R := C.valuation.valuationSubring
      let κ := ResidueField R
      let _ : Algebra k κ := (ResidueField.map i).toAlgebra
      R.subtype.comp i = b.comp A.subtype ∧
      r.toRingHom.comp (algebraMap k κ) = algebraMap k (ResidueField V) ∧
      ∃ (_ : IsAlgClosed κ) (_ : IsSepClosure k κ)
        (Z : Type) (_ : Field Z) (_ : Algebra E Z) (_ : IsAlgClosure E Z)
        (g : K →+* Z) (e : V.inertiaSubgroup F ≃* (Z ≃ₐ[E] Z)),
        (algebraMap E Z).comp b = g.comp (algebraMap F K) ∧
        (∀ s z, e s (g z) = g (s.val.val z)) ∧
        ∃ ρ : Gal(K/F) →* Gal(κ/k), Function.Surjective ρ ∧
          ∀ σ : Gal(K/F), ∃ (t : R ≃+* R) (τ : E ≃+* E) (α : Z ≃+* Z),
            t.toRingHom.comp i = i ∧
            τ.toRingHom.comp R.subtype = R.subtype.comp t.toRingHom ∧
            τ.toRingHom.comp b = b ∧
            (ρ σ).toRingEquiv = ResidueField.mapEquiv t ∧
            α.toRingHom.comp (algebraMap E Z) = (algebraMap E Z).comp τ.toRingHom ∧
            α.toRingHom.comp g = g.comp σ.toRingHom := by
  intro A k V
  let _ : Algebra A K := ((algebraMap F K).comp A.subtype).toAlgebra
  let _ : IsScalarTower A F K := IsScalarTower.of_algebraMap_eq' rfl
  let _ : IsScalarTower A V K := IsScalarTower.of_algebraMap_eq' rfl
  let _ : Algebra.IsIntegral k (ResidueField V) := henselianResidueExtension_isIntegral v w
  have hResidue : algebraMap k (ResidueField V) = ResidueField.map (algebraMap A V) := by
    apply RingHom.ext
    intro a
    obtain ⟨z, rfl⟩ := residue_surjective a
    rw [Valuation.HasExtension.algebraMap_residue_eq_residue_algebraMap v w,
      ResidueField.map_residue]
  obtain ⟨E, hE, C, i, hi, b, r, hb, hr, Z, hZ, hEZ, hClosure, g, e, hField, hInertia, hActions⟩ :=
    exists_fixed_completedValuationComparison A F K V hResidue
  let _ : Field E := hE
  let _ : IsLocalHom i := hi
  let R := C.valuation.valuationSubring
  let κ := ResidueField R
  let _ : Algebra k κ := (ResidueField.map i).toAlgebra
  have hrAlg : r.toRingHom.comp (algebraMap k κ) = algebraMap k (ResidueField V) :=
    hr.trans hResidue.symm
  let _ : IsAlgClosed (ResidueField V) :=
    IsLocalRing.isAlgClosed_residueField_of_isIntegrallyClosed (↥V) K
  let _ : IsAlgClosed κ := IsAlgClosed.of_ringEquiv (ResidueField V) κ r.symm
  let rA : κ ≃ₐ[k] ResidueField V := AlgEquiv.ofCommutes r (RingHom.congr_fun hrAlg)
  let _ : Algebra.IsAlgebraic k κ := rA.symm.isAlgebraic
  let _ : IsSepClosure k κ := ⟨inferInstance, inferInstance⟩
  obtain ⟨ρ, hρ, hLabel⟩ := exists_henselianCompletedResidueLabels v w r hrAlg
  refine ⟨E, hE, C, i, hi, b, r, hb, hrAlg, inferInstance, inferInstance,
    Z, hZ, hEZ, hClosure, g, e, hField, hInertia, ρ, hρ, ?_⟩
  intro σ
  let d := henselianGalToDecomposition v w σ
  obtain ⟨t, τ, α, ht, hτ, hbτ, hrσ, hα, hσ⟩ := hActions d
  have hD : ResidueField.mapEquiv (MulSemiringAction.toRingAut (decompositionGroup F V) V d) =
      (henselianResidueAction v w σ).toRingEquiv := by
    apply RingEquiv.ext
    intro x
    obtain ⟨a, rfl⟩ := residue_surjective x
    rw [ResidueField.mapEquiv_apply, ResidueField.map_residue]
    exact (henselianResidueAction_residue v w σ a).symm
  rw [hD] at hrσ
  have hActual : (ρ σ).toRingEquiv = ResidueField.mapEquiv t := by
    apply RingEquiv.ext
    intro x
    apply r.injective
    exact congrArg (fun z : κ ≃+* ResidueField V => z x) ((hLabel σ).trans hrσ)
  exact ⟨t, τ, α, ht, hτ, hbτ, hActual, hα, hσ⟩

end AnabelianGeometry.WeightFiltration

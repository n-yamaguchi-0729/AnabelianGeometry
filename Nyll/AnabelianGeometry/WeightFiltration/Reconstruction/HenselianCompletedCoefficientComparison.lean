/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.FinitePlaceCompleteValuationModel
public import Nyll.ValuedFieldTheory.Ramification.HilbertRamification.HenselianResidueAction
public import Mathlib.FieldTheory.Perfect
import StacksFrontier.RingTheory.Valuation.StrictlyHenselian

/-! # Geometric coefficients across completion of a Henselian DVR -/

public section

noncomputable section

open IsLocalRing ValuationTheory.DiscreteValuationField
open RamificationTheory.HilbertRamification.ValuationSubring

namespace AnabelianGeometry.WeightFiltration

/-- Over an arbitrary Henselian DVR with perfect residue field, completing
an actual strict stalk supplies both geometric coefficient maps and the
identification of original inertia with the completed absolute Galois group. -/
theorem exists_completedStrictDVRComparison_of_henselian
    {K L : Type} [Field K] [CharZero K] [Field L] [Algebra K L]
    [IsAlgClosed L] [Algebra.IsAlgebraic K L]
    (v : Valuation K (WithZero (Multiplicative ℤ))) [v.IsRankOneDiscrete]
    [HenselianRing v.valuationSubring (maximalIdeal v.valuationSubring)]
    [PerfectField (ResidueField v.valuationSubring)] :
    let R := v.valuationSubring
    ∃ (V : ValuationSubring L) (h : R →+* V) (_ : IsLocalHom h),
      IsAlgClosed (ResidueField V) ∧
      ∃ (E : Type) (_ : Field E) (_ : CharZero E) (C : CompleteDVF.{0, 0} E)
        (i : R →+* C.valuationSubring) (_ : IsLocalHom i) (b : K →+* E)
        (r : ResidueField C.valuationSubring ≃+* ResidueField V),
        (C.valuation.valuationSubring.subtype).comp i = b.comp R.subtype ∧
        r.toRingHom.comp (ResidueField.map i) = ResidueField.map h ∧
        ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra E Ω) (_ : IsAlgClosure E Ω)
          (g : L →+* Ω) (e : V.inertiaSubgroup K ≃* (Ω ≃ₐ[E] Ω)),
          (algebraMap E Ω).comp b = g.comp (algebraMap K L) ∧
          ∀ (d : V.inertiaSubgroup K) (z : L), e d (g z) = g (d.val.val z) := by
  intro R
  let : IsGalois K L := isGalois_iff.mpr ⟨inferInstance, inferInstance⟩
  obtain ⟨Γ, hΓ, w, hw, _⟩ := Valuation.chevalley_exists_extension_valuation_with_pullback
    (L := L) v
  let : v.HasExtension w := hw
  let V := w.valuationSubring
  let h : R →+* V := algebraMap R V
  let : IsLocalHom h :=
    inferInstanceAs (IsLocalHom (algebraMap v.valuationSubring w.valuationSubring))
  let : Algebra.IsIntegral (ResidueField R) (ResidueField V) :=
    henselianResidueExtension_isIntegral v w
  have hResidue : algebraMap (ResidueField R) (ResidueField V) = ResidueField.map h := by
    apply RingHom.ext
    intro a
    obtain ⟨z, rfl⟩ := residue_surjective a
    rw [Valuation.HasExtension.algebraMap_residue_eq_residue_algebraMap v w,
      ResidueField.map_residue]
  have hBase : V.subtype.comp h = (algebraMap K L).comp R.subtype := rfl
  have hC := exists_primeValuation_completeValuationComparison v V h hBase hResidue 1
  obtain ⟨E, hE, C, i, hi, b, _, _, r, hb, _, _, hr, _, Ω, hΩ, hAlg, hCl,
    g, _, hg, _, _, e, he⟩ := hC
  let : Field E := hE
  let : CharZero E := charZero_of_injective_ringHom b.injective
  exact ⟨V, h, inferInstance, IsLocalRing.isAlgClosed_residueField_of_isIntegrallyClosed (↥V) L,
    E, hE, inferInstance, C, i, hi, b, r, hb, hr, Ω, hΩ, hAlg, hCl, g, e, hg, he⟩

end AnabelianGeometry.WeightFiltration

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.FinitelyGeneratedPrimeResidueModel
public import Nyll.GaloisCohomology.FieldTheory.NormalArithmeticSubalgebra
public import Nyll.ValuedFieldTheory.LocalField.DiscreteValuationField.PadicPrimeValuation

/-! # A prime-residue valuation on the original finitely generated field -/

public section

noncomputable section

open IsLocalRing

namespace AnabelianGeometry.WeightFiltration

/-- An integral arithmetic model has a discrete valuation on its original
fraction field, containing all of its coefficients and avoiding any finite
set of residue characteristics. The residue field is the actual prime field. -/
theorem exists_primeResidueValuation_of_finiteType_model
    {K : Type} [Field K] [CharZero K] (S : Subalgebra ℤ K) (hS : S.FG)
    [IsFractionRing S K] (bad : Finset ℕ) :
    ∃ p : ℕ, p.Prime ∧ p ∉ bad ∧
      ∃ v : Valuation K (WithZero (Multiplicative ℤ)),
        v.IsRankOneDiscrete ∧
          ∃ i : S →+* v.valuationSubring,
            v.valuationSubring.subtype.comp i = algebraMap S K ∧
              Nonempty (ResidueField v.valuationSubring ≃+* ZMod p) := by
  obtain ⟨T, hST, hT, hSmooth, _, hFracT⟩ := Subalgebra.exists_le_normal_int_model_of_fg S hS
  let _ : Algebra.FiniteType ℤ T := (Subalgebra.fg_iff_finiteType T).mp hT
  let _ : Algebra.Smooth ℤ T := hSmooth
  let _ : IsFractionRing T K := hFracT
  obtain ⟨p, hp, hbad, f, _⟩ := exists_primeResidue_of_finiteType_int T bad
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨v, hv, j, e, hj, _⟩ := PadicInt.exists_primeResidueValuation_of_smooth p (K := K) f
  refine ⟨p, hp, hbad, v, hv, j.comp (Subalgebra.inclusion hST).toRingHom, ?_, ⟨e⟩⟩
  rw [← RingHom.comp_assoc, hj]
  rfl

end AnabelianGeometry.WeightFiltration

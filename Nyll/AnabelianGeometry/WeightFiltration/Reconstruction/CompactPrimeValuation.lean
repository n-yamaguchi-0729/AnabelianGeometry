/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.CompactResidueLift
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.PointedLiftParameterStage
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.PrimeValuationAtStages

/-! # Lifting unmarked isomorphisms at a common prime-residue valuation -/

public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.SmoothProperCurve CategoryTheory CategoryTheory.Limits
open IsLocalRing

namespace AnabelianGeometry.WeightFiltration

/-- One prime valuation, avoiding an arbitrary finite set of characteristics,
simultaneously lifts all unmarked isomorphisms of the special fibres. Here
the finitely many candidate sections are given on the coefficient model. -/
theorem exists_compactPrimeValuation_of_targetSections
    (k Ω : Type) [Field k] [CharZero k] [Field.FG k] [Field Ω] [Algebra k Ω]
    [IsSepClosure k Ω] [IsAlgClosed Ω] [CharZero Ω] (E : FiniteGaloisIntermediateField k Ω)
    (R : Subalgebra ℤ E) (hR : R.FG) [IsFractionRing R E]
    {C D : Scheme} (c : C ⟶ Spec (.of R)) (d : D ⟶ Spec (.of R))
    [IsProper c] [IsProper d] [SmoothOfRelativeDimension 1 c] [SmoothOfRelativeDimension 1 d]
    [GeometricallyConnected c] [GeometricallyConnected d]
    [GeometricallyIntegral c] [GeometricallyIntegral d]
    {I : Type} [Finite I] (m : Spec (.of R) ⟶ C) (n : I → (Spec (.of R) ⟶ D))
    (hm : m ≫ c = 𝟙 _) (hn : ∀ i, n i ≫ d = 𝟙 _)
    (hC : 2 ≤ geometricGenus E (pullback.snd c (Spec.algebraMap R E)))
    (hD : 2 ≤ geometricGenus E (pullback.snd d (Spec.algebraMap R E)))
    (r : R) (hr : r ≠ 0)
    (hcover : ∀ {p : ℕ} [Fact p.Prime] (χ : R →+* ZMod p), χ r ≠ 0 →
      MarkImageCover c d m n (Spec.map (CommRingCat.ofHom χ))) (bad : Finset ℕ) :
    ∃ (F : FiniteGaloisIntermediateField k Ω) (hEF : E ≤ F),
      let L := IntermediateField.extendScalars ((FiniteGaloisIntermediateField.le_iff E F).mp hEF)
      ∃ (p : ℕ), p.Prime ∧ p ∉ bad ∧ ∃ v : Valuation L (WithZero (Multiplicative ℤ)),
        v.IsRankOneDiscrete ∧ Nonempty (ResidueField v.valuationSubring ≃+* ZMod p) ∧
        ∃ η : R →+* v.valuationSubring,
          v.valuationSubring.subtype.comp η = (algebraMap E L).comp R.val.toRingHom ∧
          let s := Spec.map (CommRingCat.ofHom (residue v.valuationSubring))
          let a := Spec.map (CommRingCat.ofHom η)
          CompactResidueLift s (pullback.snd c a) (pullback.snd d a) := by
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap k E).injective
  choose P hP using fun i => exists_pointedLift_parameterStage Ω R hR c d m (n i) hm (hn i) hC hD
  obtain ⟨F, hEF, p, hp, hpBad, v, hv, ⟨e⟩, η, hη, hu, hLift⟩ :=
    exists_primeValuation_lifting_parameterStages k Ω E R hR P r hr bad
  have : Fact p.Prime := ⟨hp⟩
  have : v.IsRankOneDiscrete := hv
  have : IsDiscreteValuationRing v.valuationSubring := inferInstance
  refine ⟨F, hEF, p, hp, hpBad, v, hv, ⟨e⟩, η, hη, ?_⟩
  exact compactResidueLift_of_pointedLiftAt _ _ c d m n hm hn
    (markImageCover_of_primeField η e hu hcover) (fun i => hP i η (hLift i))

end AnabelianGeometry.WeightFiltration

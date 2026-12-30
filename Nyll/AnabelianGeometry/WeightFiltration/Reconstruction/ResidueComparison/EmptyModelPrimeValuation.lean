/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.CompactPrimeValuationModel
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.GenericFibreGenus
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.ResidueComparison.EmptyChosenPlacePair
public import Nyll.SchemeTheory.Morphisms.GeometricallyIntegralDescent
public import Nyll.SchemeTheory.Morphisms.SmoothGeometricallyIntegral

/-! # Prime-residue lifting from a model with a single auxiliary section -/

public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.SmoothProperCurve CategoryTheory CategoryTheory.Limits
open IsLocalRing

namespace AnabelianGeometry.WeightFiltration

private theorem properModel_genus
    {k E T : Type} [Field k] [Field E] [CommRing T] [Algebra k E] [Algebra T E]
    {C X : Scheme} (c : C ⟶ Spec (.of k)) [IsProper c]
    [SmoothOfRelativeDimension 1 c] [GeometricallyIntegral c]
    (f : X ⟶ Spec (.of T)) [GeometricallyIntegral f]
    {u : pullback c (Spec.algebraMap k E) ⟶ X}
    (hu : IsPullback u (pullback.snd c (Spec.algebraMap k E)) f (Spec.algebraMap T E)) :
    SmoothProperCurve.geometricGenus k c =
      SmoothProperCurve.geometricGenus E (pullback.snd f (Spec.algebraMap T E)) := by
  have : IsIntegral C := GeometricallyIntegral.isIntegral_of_subsingleton c
  exact (geometricGenus_pullback_snd_field k E c).symm.trans
    (geometricGenus_eq_of_iso E _ _ hu.isoPullback hu.isoPullback_hom_snd)

/-- When both original curves are proper, the auxiliary coefficient models
produce a prime-residue valuation and paired open models above the same
finite Galois stage. Every residue isomorphism lifts on those models. -/
theorem exists_primeValuation_of_empty_models
    (k Ω : Type) [Field k] [CharZero k] [Field.FG k] [Field Ω] [Algebra k Ω]
    [IsSepClosure k Ω] [IsAlgClosed Ω] [CharZero Ω] (E : FiniteGaloisIntermediateField k Ω)
    (T : Subalgebra ℤ E) (hT : T.FG) [IsFractionRing T E]
    {C D X Y U V : Scheme} (c : C ⟶ Spec (.of k)) (d : D ⟶ Spec (.of k))
    [IsProper c] [IsProper d] [SmoothOfRelativeDimension 1 c] [SmoothOfRelativeDimension 1 d]
    [GeometricallyIntegral c] [GeometricallyIntegral d]
    (j : X ⟶ C) (i : Y ⟶ D) [IsIso j] [IsIso i]
    (M N : Type) [IsEmpty M] [IsEmpty N]
    (f : U ⟶ Spec (.of T)) (g : V ⟶ Spec (.of T))
    [IsProper f] [IsProper g] [SmoothOfRelativeDimension 1 f] [SmoothOfRelativeDimension 1 g]
    [GeometricallyConnected f] [GeometricallyConnected g]
    {u : pullback c (Spec.algebraMap k E) ⟶ U} {v : pullback d (Spec.algebraMap k E) ⟶ V}
    (hu : IsPullback u (pullback.snd c (Spec.algebraMap k E)) f (Spec.algebraMap T E))
    (hv : IsPullback v (pullback.snd d (Spec.algebraMap k E)) g (Spec.algebraMap T E))
    (m : Spec (.of T) ⟶ U) (hm : m ≫ f = 𝟙 _)
    (hC : 2 ≤ SmoothProperCurve.geometricGenus k c)
    (hD : 2 ≤ SmoothProperCurve.geometricGenus k d) (bad : Finset ℕ) :
    ∃ (F : FiniteGaloisIntermediateField k Ω) (hEF : E ≤ F),
      let L := IntermediateField.extendScalars ((FiniteGaloisIntermediateField.le_iff E F).mp hEF)
      ∃ (p : ℕ), p.Prime ∧ p ∉ bad ∧ ∃ v : Valuation L (WithZero (Multiplicative ℤ)),
        v.IsRankOneDiscrete ∧ Nonempty (ResidueField v.valuationSubring ≃+* ZMod p) ∧
        let A := v.valuationSubring
        let s := Spec.map (CommRingCat.ofHom (residue A))
        ∃ (left : ChosenPlaceOpenCurve (F := L) (A := A) (j ≫ c) M)
          (right : ChosenPlaceOpenCurve (F := L) (A := A) (i ≫ d) N),
        MarkedResidueOpenIsomorphismsLift s left.base right.base
          left.boundary.supportComplement.ι right.boundary.supportComplement.ι := by
  have : Smooth f := SmoothOfRelativeDimension.smooth 1 f
  have : Smooth g := SmoothOfRelativeDimension.smooth 1 g
  have : GeometricallyIntegral f := Smooth.geometricallyIntegral_of_geometricallyConnected f
  have : GeometricallyIntegral g := Smooth.geometricallyIntegral_of_geometricallyConnected g
  have : IsIntegral V := GeometricallyIntegral.isIntegral_of_flat_of_universallyOpen g
  obtain ⟨F, hEF, p, hp, hpBad, w, hw, he, η, hη, Z, W, fA, gA, a, b, ha, hb, hLift⟩ :=
    exists_compactPrimeValuation_of_auxiliarySection k Ω E T hT f g m hm
      (hC.trans_eq (properModel_genus c f hu)) (hD.trans_eq (properModel_genus d g hv)) bad
  let L := IntermediateField.extendScalars ((FiniteGaloisIntermediateField.le_iff E F).mp hEF)
  refine ⟨F, hEF, p, hp, hpBad, w, hw, he, ?_⟩
  exact exists_emptyChosenPlacePair_of_compactLift (L := L) η hη c d j i f g hu hv
    ha hb M N hLift

end AnabelianGeometry.WeightFiltration

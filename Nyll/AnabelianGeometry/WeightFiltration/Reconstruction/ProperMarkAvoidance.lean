/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Models.Construction.LiteralArithmeticCurveModel
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.GenericFibreGenus
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.ProperGenericMarkExclusion
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.VariableMarkAvoidance
public import Nyll.SchemeTheory.FunctionFields.StructureMorphism
public import Nyll.SchemeTheory.Morphisms.DominantBaseChange
import StacksFrontier.AlgebraicGeometry.FunctionField.DominantMap

/-! # Uniform restriction on the images of an auxiliary point of a proper model -/

public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.SmoothProperCurve AlgebraicCurve
open CategoryTheory CategoryTheory.Limits TopologicalSpace

namespace AnabelianGeometry.WeightFiltration

/-- The field of fractions maps dominantly to the integral affine base. -/
theorem fractionField_dominant
    (T E : Type) [CommRing T] [IsDomain T] [Field E] [Algebra T E] [IsFractionRing T E] :
    IsDominant (Spec.algebraMap T E) := by
  rw [isDominant_iff]
  change DenseRange (PrimeSpectrum.comap (algebraMap T E))
  apply (PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical _).mpr
  rw [(RingHom.injective_iff_ker_eq_bot _).mp (IsFractionRing.injective T E)]
  exact bot_le

/-- The image of an auxiliary source section under any prime-field fibre
isomorphism avoids one fixed dense open of the proper target model. -/
theorem exists_open_avoiding_marked_images
    {T : Type} [CommRing T] [IsDomain T] [Algebra.FiniteType ℤ T]
    (E : Type) [Field E] [CharZero E] [Algebra T E] [IsFractionRing T E]
    {C D : Scheme} [IsIntegral D]
    (c : C ⟶ Spec (.of T)) (d : D ⟶ Spec (.of T))
    [IsProper c] [IsProper d] [SmoothOfRelativeDimension 1 c] [SmoothOfRelativeDimension 1 d]
    [GeometricallyConnected c] [GeometricallyConnected d]
    [GeometricallyIntegral c] [GeometricallyIntegral d]
    (m : Spec (.of T) ⟶ C) (hm : m ≫ c = 𝟙 _)
    (hC : 2 ≤ geometricGenus E (pullback.snd c (Spec.algebraMap T E)))
    (hD : 2 ≤ geometricGenus E (pullback.snd d (Spec.algebraMap T E))) :
    ∃ U : D.Opens, genericPoint D ∈ U ∧
      ∀ {p : ℕ} [Fact p.Prime] (y : Spec (.of (ZMod p)) ⟶ D),
        MarkedIsomorphismAt c d (y ≫ d) ((y ≫ d) ≫ m) y →
          y (IsLocalRing.closedPoint (ZMod p)) ∉ U := by
  let b := Spec.algebraMap T E
  let Y := pullback d b
  let dE := pullback.snd d b
  have : Smooth d := SmoothOfRelativeDimension.smooth 1 d
  have : IsNoetherianRing T := Algebra.FiniteType.isNoetherianRing ℤ T
  have : IsLocallyNoetherian D := LocallyOfFiniteType.isLocallyNoetherian d
  have : SmoothOfRelativeDimension 1 dE :=
    (smoothOfRelativeDimension_isStableUnderBaseChange 1).of_isPullback
      (IsPullback.of_hasPullback d b) inferInstance
  have : IsIntegral Y := GeometricallyIntegral.isIntegral_of_subsingleton dE
  let K := Y.functionField
  let : Algebra E K := (baseToFunctionField dE).toAlgebra
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap E K).injective
  have : Algebra.Transcendental E K := genericTranscendence dE
  have : Algebra.EssFiniteType E K := (literalCurveModel_functionField_properties dE).2
  have : Algebra.EssFiniteType T E :=
    Algebra.EssFiniteType.of_isLocalization E (nonZeroDivisors T)
  have : Algebra.EssFiniteType ℤ E := Algebra.EssFiniteType.comp ℤ T E
  have : Algebra.EssFiniteType ℤ K := Algebra.EssFiniteType.comp ℤ E K
  let y : Spec (.of K) ⟶ Y := Y.fromSpecStalk (genericPoint Y)
  let q := y ≫ pullback.fst d b
  have : IsPreimmersion b := IsPreimmersion.of_isLocalization (nonZeroDivisors T)
  have : IsDominant b := fractionField_dominant T E
  have : IsDominant y := isDominant_fromSpecStalk_genericPoint Y
  have : IsDominant (pullback.fst d b) := isDominant_pullback_fst_of_isOpenMap d b d.isOpenMap
  have hy : y ≫ pullback.snd d b = Spec.algebraMap E K :=
    fromSpecStalk_genericPoint_comp_base dE
  have hq : Spec.algebraMap E K ≫ b = q ≫ d := by
    unfold q
    rw [← hy, Category.assoc, Category.assoc, pullback.condition]
  have hgC := geometricGenus_of_fieldFibre_tower c b hq
  have hgD := geometricGenus_of_fieldFibre_tower d b hq
  exact exists_open_avoiding_marked_images_of_generic (AlgebraicClosure K) c d m hm q
    (hC.trans_eq hgC.symm) (hD.trans_eq hgD.symm)
    (not_markedIsomorphismAt_generic_model c d m hm b hD y hy)

end AnabelianGeometry.WeightFiltration

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.Purity.PuncturedSpectrumConnectedNormalizationFiberComparison
public import Nyll.EtaleFundamentalGroups.Purity.PuncturedSpectrumPurityNormalization
public import Nyll.EtaleFundamentalGroups.FiniteEtale.FunctionField
public import Nyll.EtaleFundamentalGroups.FiniteEtale.Integral

/-!
# Literal integral closures under punctured purity

Punctured purity makes the canonical relative function-field normalization
finite etale.  The normalization comparison with the spectrum of the literal
integral closure then transports this scheme-level conclusion back to the
underlying algebra.
-/

@[expose] public section

noncomputable section

open CategoryTheory
open CategoryTheory.PreGaloisCategory

namespace AlgebraicGeometry.FiniteEtale

universe u

/-- Under punctured purity, the literal integral closure attached to a
connected punctured cover is etale over the local base. -/
theorem connectedPuncturedCover_integralClosure_etale_of_hasPuncturedPurity
    (R : Type u) [CommRing R] [IsDomain R] [IsIntegrallyClosed R]
    [IsLocalRing R] [IsNoetherianRing R]
    [IsIntegral (Scheme.puncturedSpectrum R)]
    (hpos : (1 : WithBot ℕ∞) ≤ ringKrullDim R)
    (hpurity : HasPuncturedPurity R)
    (W : FiniteEtale (Scheme.puncturedSpectrum R)) [IsConnected W] :
    let U := Scheme.puncturedSpectrum R
    let j : U ⟶ Spec (.of R) := Scheme.puncturedSpectrumInclusion R
    let : Nonempty U :=
      Scheme.puncturedSpectrum_nonempty_of_one_le_ringKrullDim R hpos
    let : IsIntegral U := isIntegral_of_isOpenImmersion j
    let : Algebra R U.functionField :=
      puncturedSpectrumFunctionFieldAlgebraOfPositiveDimension R hpos
    let : IsFractionRing R U.functionField :=
      puncturedSpectrumFunctionField_isFractionRing_of_positiveDimension R hpos
    let : IsIntegral W.left :=
      EtaleFundamentalGroups.isIntegral_left_of_isConnected_finiteEtale W
    let : Algebra U.functionField W.left.functionField :=
      EtaleFundamentalGroups.finiteEtaleFunctionFieldAlgebra W
    let : Algebra R W.left.functionField :=
      ((algebraMap U.functionField W.left.functionField).comp
        (algebraMap R U.functionField)).toAlgebra
    let : IsScalarTower R U.functionField W.left.functionField :=
      IsScalarTower.of_algebraMap_eq' rfl
    Algebra.Etale R (integralClosure R W.left.functionField) := by
  intro U j hU hIntegralU algebraR_U hFractionU hIntegralW algebraU_W algebraR_W tower
  let C := integralClosure R W.left.functionField
  let g : Spec (.of W.left.functionField) ⟶ Spec (.of R) :=
    connectedCoverGenericComposite W ≫ j
  let z : g.normalization ⟶ Spec (.of R) := g.fromNormalization
  let e : g.normalization ≅ Spec (.of C) :=
    connectedPuncturedCoverGenericNormalizationIsoSpecIntegralClosure
      R hpos W
  have hz : IsFiniteEtale z :=
    connectedPuncturedCoverGenericNormalization_isFiniteEtale_of_hasPuncturedPurity
      R hpurity W
  have hcomp : IsFiniteEtale
      (e.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap R C))) := by
    rw [connectedPuncturedCoverGenericNormalizationIsoSpecIntegralClosure_hom_fromSpec]
    exact hz
  have hSpec : IsFiniteEtale
      (Spec.map (CommRingCat.ofHom (algebraMap R C))) := by
    have hinv : IsFiniteEtale e.inv := by constructor
    simpa only [Iso.inv_hom_id_assoc] using
      (MorphismProperty.comp_mem (@IsFiniteEtale : MorphismProperty Scheme.{u})
        e.inv _ hinv hcomp)
  have hRing : (algebraMap R C).FiniteEtale := IsFiniteEtale.SpecMap_iff.mp hSpec
  exact (RingHom.finiteEtale_algebraMap_iff.mp hRing).1

end AlgebraicGeometry.FiniteEtale

end

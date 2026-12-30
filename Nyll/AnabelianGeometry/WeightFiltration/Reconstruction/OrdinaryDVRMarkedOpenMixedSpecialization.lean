/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.CompletedPlaceScalarSetup
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.OrdinaryDVRCompletionCoefficients
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.OriginalMarkedOpenMixedSpecialization

/-! # The finite mixed criterion on the original DVR -/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.FiniteEtale AlgebraicGeometry.SmoothProperCurve
open CategoryTheory CategoryTheory.Limits EtaleFundamentalGroups EtaleFundamentalGroups.Tame
open IsLocalRing ProCGroups ProCGroups.Abelian ProCGroups.Abelian.MixedAbelianProSigma
open ValuationTheory.DiscreteValuationField

namespace AnabelianGeometry.WeightFiltration

/-- The finite mixed criterion holds on the geometric fibres of the given
punctured curve over a henselian DVR with perfect residue field. The
original coefficient algebra and the original boundary define the fibres. -/
theorem exists_ordinaryDVRMarkedOpenMixedSpecialization
    (A F K : Type) [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [HenselianRing A (maximalIdeal A)] [PerfectField (ResidueField A)]
    [Field F] [CharZero F] [Algebra A F] [IsFractionRing A F]
    [Field K] [Algebra F K] [IsAlgClosed K] [Algebra.IsAlgebraic F K]
    [Algebra A K] [IsScalarTower A F K]
    {C : Scheme} (c : C ⟶ Spec (.of A)) [IsProper c]
    [SmoothOfRelativeDimension 1 c] [GeometricallyConnected c]
    (I : C.IdealSheafData) [IsFiniteEtale (I.subschemeι ≫ c)] [Nonempty I.subscheme]
    (r : ℕ) [CharP (ResidueField A) r]
    (sigma : Set ℕ) (hr : r = 0 ∨ r ∉ sigma) :
    let k := ResidueField A
    let f := I.supportComplement.ι ≫ c
    let η := Spec.algebraMap A K
    let s := Spec.map (CommRingCat.ofHom (residue A))
    let X := Limits.pullback η f
    let cₛ := Limits.pullback.fst s c
    let iₛ := coefficientModelMap s c I.supportComplement.ι
    ∃ (κ : Type) (_ : Field κ) (_ : Algebra k κ) (_ : IsAlgClosure k κ)
      (_ : IsSepClosure k κ),
      let β := Spec.algebraMap k κ
      let Z := Limits.pullback cₛ β
      let d := Limits.pullback.snd cₛ β
      let Y := Limits.pullback β (iₛ ≫ cₛ)
      let j := coefficientModelMap β cₛ iₛ ≫ (pullbackSymmetry β cₛ).hom
      ∃ (_ : IsIntegral Z) (_ : IsIntegral Y) (_ : IsOpenImmersion j)
        (Ω Λ : Type) (_ : Field Ω) (_ : IsSepClosed Ω)
        (_ : Field Λ) (_ : IsSepClosed Λ)
        (x : Spec (.of Ω) ⟶ X) (y : Spec (.of Λ) ⟶ Y)
        (sp : MixedAbelianProSigma.Quotient (G := π₁ᵉᵗ(x)) sigma →ₜ*
          MixedAbelianProSigma.Quotient (G := π₁ᵗ(d, j, y)) sigma),
        Function.Surjective sp ∧ FiniteSpecializationFactorCriterion sp := by
  intro k f η s X cₛ iₛ
  let : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
  obtain ⟨_, _, _, E, hE, hCharE, FC, i, hi, b, _, hb, _, hκ, hSepκ,
    L, hL, hEL, hCl, g, _, hg, _⟩ := exists_ordinaryDVRCompletedCoefficients A F K
  let : Field E := hE
  let : CharZero E := hCharE
  let R := FC.valuation.valuationSubring
  let κ := ResidueField R
  let : IsLocalHom i := hi
  let : IsDiscreteValuationRing R := FC.valuationSubring_isDiscreteValuationRing
  let : HenselianLocalRing R := completedPlace_valuationSubring_henselianLocalRing FC
  let : HenselianRing R (maximalIdeal R) := FC.henselianRing
  let : IsAdicComplete (maximalIdeal R) R := FC.isAdicComplete
  let : Algebra k κ := (ResidueField.map i).toAlgebra
  let : IsAlgClosed κ := hκ
  let : IsSepClosure k κ := hSepκ
  let : IsAlgClosure k κ := ⟨inferInstance, inferInstance⟩
  let : Field L := hL
  let : Algebra E L := hEL
  let : IsAlgClosure E L := hCl
  let : IsAlgClosed L := hCl.isAlgClosed
  let : Algebra K L := g.toAlgebra
  let : Algebra R L := ((algebraMap E L).comp R.subtype).toAlgebra
  let : IsScalarTower R E L := IsScalarTower.of_algebraMap_eq' rfl
  have hGeneric : (algebraMap R L).comp i = (algebraMap K L).comp (algebraMap A K) := by
    calc
      (algebraMap R L).comp i = (algebraMap E L).comp (R.subtype.comp i) := rfl
      _ = (algebraMap E L).comp (b.comp (algebraMap A F)) :=
        congrArg (fun a => (algebraMap E L).comp a) hb
      _ = ((algebraMap E L).comp b).comp (algebraMap A F) := rfl
      _ = (g.comp (algebraMap F K)).comp (algebraMap A F) :=
        congrArg (fun a => a.comp (algebraMap A F)) hg
      _ = g.comp ((algebraMap F K).comp (algebraMap A F)) := rfl
      _ = (algebraMap K L).comp (algebraMap A K) :=
        congrArg (fun a => g.comp a) (IsScalarTower.algebraMap_eq A F K).symm
  exact ⟨κ, inferInstance, inferInstance, inferInstance, inferInstance,
    exists_originalMarkedOpenMixedSpecialization_of_completedCoefficients
      R i hGeneric rfl c I r sigma hr⟩

end AnabelianGeometry.WeightFiltration

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.FinitePlaceOriginalValuation
public import Nyll.EtaleFundamentalGroups.StrictHenselian.StrictStalkValuationActionCompletion
public import Nyll.EtaleFundamentalGroups.StrictHenselian.GeometricStalkResidueClosure
public import Mathlib.Algebra.Field.ZMod
public import StacksFrontier.RingTheory.Valuation.StrictlyHenselian

/-! # The equivariant completed strict stalk at a finite place -/

public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme CategoryTheory
open ValuationTheory.DiscreteValuationField IsLocalRing NumberField IsDedekindDomain
open ClassFieldTower.Martinet.Shafarevich
open EtaleFundamentalGroups.StrictHenselian
open scoped NumberField

namespace AnabelianGeometry.WeightFiltration

/-- The chosen finite place and original decomposition element act through
the same strict stalk on the global and completed generic coefficients. -/
theorem exists_finitePlace_equivariantStrictStalkCompletion
    (F : Type) [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))
    (σ : finitePlaceAbsoluteDecompositionGroup F v) :
    let A := (v.valuation F).valuationSubring
    let L := AlgebraicClosure F
    let V := finitePlaceAbsoluteValuationSubring F v
    let _ : IsLocalHom (finitePlaceValuationRingToAbsolute F v) :=
      finitePlaceValuationRingToAbsolute_isLocalHom F v
    let τ := MulSemiringAction.toRingAut
      (RamificationTheory.HilbertRamification.ValuationSubring.decompositionGroup F V) V
      (finitePlaceAbsoluteDecompositionValuationEquiv F v σ)
    let _ : HenselianLocalRing V :=
      (strictlyHenselianLocalRing_of_isIntegrallyClosed (↥V)
        (AlgebraicClosure F)).toHenselianLocalRing
    let _ : IsAlgClosed (ResidueField V) :=
      IsLocalRing.isAlgClosed_residueField_of_isIntegrallyClosed (↥V) (AlgebraicClosure F)
    let δ := (residue V).comp (finitePlaceValuationRingToAbsolute F v)
    let _ : IsLocalHom δ := RingHom.isLocalHom_comp _ _
    let D := geometricStalk (Spec.map (CommRingCat.ofHom δ))
    let φ := geometricStalkStructureMap δ
    let i := geometricStalkToHenselian (finitePlaceValuationRingToAbsolute F v)
    let j := (algebraMap V L).comp i
    let _ : IsDiscreteValuationRing D := geometricStalk_isDiscreteValuationRing δ
    ∃ (hJ : Function.Injective j) (E : D ≃+* D),
      (∀ a : A, E (φ a) = φ a) ∧
      (∀ d : D, geometricStalkEvaluation (Spec.map (CommRingCat.ofHom δ)) (E d) =
        ResidueField.mapEquiv τ (geometricStalkEvaluation (Spec.map (CommRingCat.ofHom δ)) d)) ∧
      let K := FractionRing D
      let jK : K →+* L := IsFractionRing.lift hJ
      let W := henselianDVFOfFractionRing D K
      let ρ : K ≃+* K := IsFractionRing.ringEquivOfRingEquiv E
      let C := W.toDVF.completionRingEquiv W.toDVF ρ (dvr_fractionRingEquiv_isEquiv D K E)
      ∃ (Ω : Type) (_ : Field Ω) (_ : IsAlgClosed Ω)
        (f : W.valuation.Completion →+* Ω) (g : L →+* Ω) (a : Ω ≃+* Ω),
        f.comp (algebraMap K W.valuation.Completion) = g.comp jK ∧
        a.toRingHom.comp f = f.comp C.toRingHom ∧
        a.toRingHom.comp g = g.comp σ.val.toRingHom := by
  intro A L V hf τ hHen hAlg δ hδ D φ i j hD
  let _ : IsDiscreteValuationRing A := by
    change IsDiscreteValuationRing ↥(v.valuation F).valuationSubring
    rw [← v.valuationSubringAtPrime_eq_valuationSubring]
    exact IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain
      (𝓞 F) v.ne_bot (v.valuationSubringAtPrime F)
  let _ : Algebra A V := (finitePlaceValuationRingToAbsolute F v).toAlgebra
  let tower : IsScalarTower A V L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have h := finitePlaceValuationRingToAbsolute_decomposition F v σ
  exact @exists_strictStalk_valuationEquivariant_completionField A F L _ _ _ _ _ _ _ _ _ _ _
    _ _ V _ tower _ τ σ.val.toRingEquiv h.1 h.2

/-- The residue label base uses the actual map from the original local ring.
At a degree-one place its two descriptions agree on the prime field. -/
theorem finitePlaceResidueDecomposition_baseMap
    (F : Type) [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))
    (p : ℕ) [Fact p.Prime]
    (hprime : Nonempty (ResidueField (v.valuation F).valuationSubring ≃+* ZMod p)) :
    let A := (v.valuation F).valuationSubring
    let V := finitePlaceAbsoluteValuationSubring F v
    let k := RamificationTheory.HilbertRamification.ValuationSubring.decompositionResidueField F V
    let _ : IsLocalHom (finitePlaceValuationRingToAbsolute F v) :=
      finitePlaceValuationRingToAbsolute_isLocalHom F v
    (algebraMap k (ResidueField V)).comp
      (finitePlaceBaseResidueEquivDecompositionResidue F v).toRingHom =
        ResidueField.map (R := A) (S := V) (finitePlaceValuationRingToAbsolute F v) := by
  intro A V k hlocal
  obtain ⟨e⟩ := hprime
  apply RingHom.ext
  intro a
  obtain ⟨n, hn⟩ := ZMod.natCast_zmod_surjective (e a)
  have ha : (n : ResidueField A) = a := e.injective ((map_natCast e n).trans hn)
  rw [← ha, map_natCast, map_natCast]

/-- The selected degree-one residue has the original prime cardinality
and the actual residue extension is its separable closure. -/
theorem finitePlaceResidueDecomposition_primeField
    (F : Type) [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))
    (p : ℕ) [Fact p.Prime]
    (hprime : Nonempty (ResidueField (v.valuation F).valuationSubring ≃+* ZMod p)) :
    let V := finitePlaceAbsoluteValuationSubring F v
    let k := RamificationTheory.HilbertRamification.ValuationSubring.decompositionResidueField F V
    Nat.card k = p ∧ IsSepClosure k (ResidueField V) := by
  intro V k
  obtain ⟨e⟩ := hprime
  let d := (finitePlaceBaseResidueEquivDecompositionResidue F v).symm.trans e
  let _ : Finite k := Finite.of_injective d d.injective
  let _ : IsAlgClosed (ResidueField V) :=
    IsLocalRing.isAlgClosed_residueField_of_isIntegrallyClosed (↥V) (AlgebraicClosure F)
  let _ : Algebra.IsAlgebraic k (ResidueField V) :=
    (RamificationTheory.HilbertRamification.ValuationSubring.decompositionResidueExtension_normal
      (K := F) V).toIsAlgebraic
  exact ⟨(Nat.card_congr d.toEquiv).trans (Nat.card_zmod p),
    ⟨inferInstance, inferInstance⟩⟩

/-- At a degree-one place the geometric stalk residue equals the literal
residue field of the chosen valuation ring in the global algebraic closure. -/
theorem finitePlaceStrictStalk_residueEmbedding_bijective
    (F : Type) [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))
    (p : ℕ) [Fact p.Prime]
    (hprime : Nonempty (ResidueField (v.valuation F).valuationSubring ≃+* ZMod p)) :
    let V := finitePlaceAbsoluteValuationSubring F v
    let δ := (residue V).comp (finitePlaceValuationRingToAbsolute F v)
    Function.Bijective (geometricStalkResidueEmbedding
      (Spec.map (CommRingCat.ofHom δ))) := by
  intro V δ
  obtain ⟨e⟩ := hprime
  let A := (v.valuation F).valuationSubring
  let k := ResidueField A
  let k' := RamificationTheory.HilbertRamification.ValuationSubring.decompositionResidueField F V
  let S := ResidueField V
  let _ : IsAlgClosed S :=
    IsLocalRing.isAlgClosed_residueField_of_isIntegrallyClosed (↥V) (AlgebraicClosure F)
  let _ : IsLocalHom (finitePlaceValuationRingToAbsolute F v) :=
    finitePlaceValuationRingToAbsolute_isLocalHom F v
  let f : k →+* S := ResidueField.map (finitePlaceValuationRingToAbsolute F v)
  let _ : Algebra k S := f.toAlgebra
  let d : k ≃+* k' := finitePlaceBaseResidueEquivDecompositionResidue F v
  have hf : (algebraMap k' S).comp d.toRingHom = f :=
    finitePlaceResidueDecomposition_baseMap F v p ⟨e⟩
  let _ : Finite k := Finite.of_injective e e.injective
  let _ : Algebra.IsAlgebraic k S :=
    Algebra.IsAlgebraic.of_ringHom_of_comp_eq d.toRingHom (RingHom.id S)
      d.surjective Function.injective_id (hf.trans (RingHom.id_comp _).symm)
  have hδ : (algebraMap k S).comp (residue A) = δ := by
    apply RingHom.ext
    intro a
    exact ResidueField.map_residue (finitePlaceValuationRingToAbsolute F v) a
  rw [← hδ]
  exact geometricStalkResidueEmbedding_bijective A S

end AnabelianGeometry.WeightFiltration

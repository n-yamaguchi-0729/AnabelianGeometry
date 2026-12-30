/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.StrictHenselian.GeometricStalkDVR
public import Nyll.EtaleFundamentalGroups.StrictHenselian.GeometricStalkResidueClosure
public import Nyll.ValuedFieldTheory.Valuation.Completion.CompletedDVRResidueAction
public import Nyll.ValuedFieldTheory.Valuation.Completion.DiscreteValuedCompletion

/-! # The completed strict stalk of a DVR and its geometric residue point -/

public section

noncomputable section

open AlgebraicGeometry IsLocalRing ValuationTheory.DiscreteValuationField

namespace EtaleFundamentalGroups.StrictHenselian

universe u

/-- The completion of the actual strict stalk is a complete DVR with its
original geometric residue field, and its closed point lies over the original
chosen geometric residue map. -/
theorem exists_geometricStalk_completeDVR_residueSquare
    (R k : Type u) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field k] [IsAlgClosed k] [Algebra (ResidueField R) k]
    [Algebra.IsSeparable (ResidueField R) k] :
    let φ := (algebraMap (ResidueField R) k).comp (residue R)
    let _ : IsLocalHom φ := RingHom.isLocalHom_comp _ _
    let S := geometricStalk (Spec.map (CommRingCat.ofHom φ))
    let M := FractionRing S
    let V := henselianDVFOfFractionRing S M
    let F := V.valuation.Completion
    let v : _root_.Valuation F V.ValueGroup := Valued.v
    let O := v.valuationSubring
    IsDiscreteValuationRing O ∧ IsAdicComplete (maximalIdeal O) O ∧
    ∃ (i : S →+* O) (_ : IsLocalHom i) (e : ResidueField O ≃+* k),
      O.subtype.comp i = (algebraMap M F).comp (algebraMap S M) ∧
      e.toRingHom.comp ((residue O).comp (i.comp (geometricStalkStructureMap φ))) = φ := by
  intro φ hφ S M V F v O
  let : Valuation.IsCompleteDiscrete v := Valuation.completion_isCompleteDiscrete V.valuation
  let e₀ : ResidueField S ≃+* k := RingEquiv.ofBijective _
    (geometricStalkResidueEmbedding_bijective R k)
  obtain ⟨i, hi, e, hMap, _, he, _⟩ :=
    exists_valuationCompletion_localRing_residue_action S M (RingEquiv.refl S)
  refine ⟨Valuation.valuationSubring_isDiscreteValuationRing v, Valuation.isAdicComplete v,
    i, hi, e.symm.trans e₀, hMap, ?_⟩
  apply RingHom.ext
  intro a
  let z := geometricStalkStructureMap φ a
  change e₀ (e.symm (residue O (i z))) = φ a
  have hz : residue O (i z) = e (residue S z) := by
    rw [← ResidueField.map_residue i z, ← he]
    rfl
  rw [hz, e.symm_apply_apply]
  exact geometricStalkStructureMap_evaluation_apply φ a

end EtaleFundamentalGroups.StrictHenselian

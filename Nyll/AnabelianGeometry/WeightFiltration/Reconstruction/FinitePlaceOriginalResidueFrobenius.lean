/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ValuedFieldTheory.Ramification.HilbertRamification.ResidueActionContinuity
public import Nyll.SawinTotallyRealTowers.FinitePlaceFrobenius
public import Nyll.ProCGroups.Topologies.QuotientMaps

/-! # Frobenius on the residue of the original valuation -/

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain IsLocalRing
open scoped NumberField
open ClassFieldTower.Martinet.Shafarevich ClassFieldTower.Sawin
open RamificationTheory.HilbertRamification.ValuationSubring
open ProCGroups ProCGroups.Generation

namespace AnabelianGeometry.WeightFiltration

variable (F : Type) [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))

local notation "V" => finitePlaceAbsoluteValuationSubring F v
local notation "D" => finitePlaceAbsoluteDecompositionGroup F v
local notation "I" => finitePlaceAbsoluteInertiaSubgroup F v
local notation "Γ" =>
  (selectedResidueField V ≃ₐ[decompositionResidueField F V] selectedResidueField V)

/-- The residue action on the original global valuation ring, with the
actual chosen algebraic closure on the global side. -/
def finitePlaceOriginalResidueHom : D →ₜ* Γ := by
  let e := finitePlaceAbsoluteDecompositionValuationEquiv F v
  have he : Continuous e := by
    apply continuous_induced_rng.2
    change Continuous (fun σ : D => (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F))
    exact continuous_subtype_val
  exact ⟨(decompositionGroupResidueAction F V).comp e.toMonoidHom,
    (decompositionGroupResidueAction_continuous F V).comp he⟩

/-- The residue label of an original decomposition element is induced by
its literal automorphism of the chosen valuation ring. -/
theorem finitePlaceOriginalResidueHom_toRingEquiv (σ : D) :
    (finitePlaceOriginalResidueHom F v σ).toRingEquiv =
      ResidueField.mapEquiv
        (MulSemiringAction.toRingAut (decompositionGroup F V) V
          (finitePlaceAbsoluteDecompositionValuationEquiv F v σ)) := by
  ext x
  obtain ⟨z, rfl⟩ := residue_surjective (R := V) x
  change decompositionGroupResidueAction F V
    (finitePlaceAbsoluteDecompositionValuationEquiv F v σ) (residue V z) = _
  rw [decompositionGroupResidueAction_residue]
  let τ := MulSemiringAction.toRingAut (decompositionGroup F V) V
    (finitePlaceAbsoluteDecompositionValuationEquiv F v σ)
  let _ : IsLocalHom τ.toRingHom :=
    isLocalHom_of_leftInverse τ.symm.toRingHom τ.symm_apply_apply
  exact (ResidueField.map_residue τ.toRingHom z).symm

/-- The residue action of the chosen Frobenius generates the residue Galois
group of the original valuation ring. -/
theorem finitePlaceOriginalResidueHom_frobenius_topologicallyGenerates :
    TopologicallyGenerates
      ({finitePlaceOriginalResidueHom F v (finitePlaceArithmeticFrobeniusLift F v)} : Set Γ) := by
  let f := finitePlaceOriginalResidueHom F v
  have hf : Function.Surjective f :=
    (decompositionGroupResidueAction_surjective F V).comp
      (finitePlaceAbsoluteDecompositionValuationEquiv F v).surjective
  have hI : I ≤ f.ker := by
    intro g hg
    change decompositionGroupResidueAction F V
      (finitePlaceAbsoluteDecompositionValuationEquiv F v g) = 1
    rw [← MonoidHom.mem_ker, decompositionGroupResidueAction_ker]
    exact hg
  let q := QuotientGroup.liftₜ I f hI
  have hq : Function.Surjective q := by
    intro t
    obtain ⟨g, rfl⟩ := hf t
    exact ⟨QuotientGroup.mk' I g, rfl⟩
  let e := finitePlaceUnramifiedDegreeEquiv F v
  have he : TopologicallyGenerates ({finitePlaceArithmeticFrobeniusClass F v} : Set (D ⧸ I)) := by
    have h := topologicallyGenerates_continuousMulEquiv_image e.symm
      ClassFormation.zHatOne_topologicallyGenerates
    rw [Set.image_singleton] at h
    exact h
  have hLift := finitePlaceArithmeticFrobeniusLift_mk F v
  rw [← hLift] at he
  have h := topologicallyGenerates_image_of_continuousMonoidHom_surjective q hq he
  rw [Set.image_singleton] at h
  exact h

end AnabelianGeometry.WeightFiltration

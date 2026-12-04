/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ClassFieldTheory.AlgebraicNumberTheory.Completion.IntegerRingComparison
public import Nyll.SawinTotallyRealTowers.FinitePlaceFrobenius

/-! # Residue Galois action at an actual finite place of a number field -/

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain
open scoped NumberField NNReal
open ClassFieldTower.Martinet.Shafarevich ClassFieldTower.Sawin
open AlgebraicNumberTheory.Valuations LocalClassFieldTheory LocalFieldTheory
open RamificationTheory.HilbertRamification.ValuationSubring
open ProCGroups

namespace AnabelianGeometry.WeightFiltration

variable (F : Type) [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))

local notation "vF" => NumberField.HeightOneSpectrum.adicAbv F v
local notation "hvF" => NumberField.HeightOneSpectrum.isNonarchimedean_adicAbv F v
local notation "Kloc" => AbsoluteValue.Completion (NumberField.HeightOneSpectrum.adicAbv F v)

local instance finitePlaceValued : Valued Kloc NNReal := finitePlaceCompletionValued vF hvF
local instance finitePlaceValuativeRel : ValuativeRel Kloc :=
  finitePlaceCompletionValuativeRel vF hvF
local instance finitePlaceLocalField : IsNonarchimedeanLocalField Kloc :=
  finitePlaceNormCompletionIsNonarchimedeanLocalField F v

local notation "Dloc" => finitePlaceAbsoluteDecompositionGroup F v
local notation "Vloc" => localSeparableValuationSubring Kloc
local notation "kres" => decompositionResidueField Kloc Vloc
local notation "Lres" => selectedResidueField Vloc
local notation "Gres" => (Lres ≃ₐ[kres] Lres)

/-- Reduction from the actual number-field decomposition group to the true
arithmetic Galois group of the residue field at the place. -/
def numberFieldPlaceResidueHom : Dloc →ₜ* Gres :=
  (localSeparableResidueAlgAction Kloc).comp
    (ContinuousMonoidHom.toContinuousMonoidHom
      (finitePlaceDecompositionGroupContinuousMulEquivSeparableAbsoluteGaloisGroup F v))

/-- Every residue action lifts in the selected original decomposition group. -/
theorem numberFieldPlaceResidueHom_surjective :
    Function.Surjective (numberFieldPlaceResidueHom F v) :=
  (localSeparableResidueAlgAction_surjective Kloc).comp
    (finitePlaceDecompositionGroupContinuousMulEquivSeparableAbsoluteGaloisGroup F v).surjective

/-- At a place with prime residue field, the chosen original arithmetic
Frobenius acts on every residue-closure coefficient by the prime power. -/
theorem numberFieldPlaceResidueHom_arithmeticFrobenius
    (p : ℕ) [Fact p.Prime] (e : kres ≃+* ZMod p) (x : Lres) :
    numberFieldPlaceResidueHom F v (finitePlaceArithmeticFrobeniusLift F v) x = x ^ p := by
  have hp : Fintype.card kres = p := (Fintype.card_congr e.toEquiv).trans (ZMod.card p)
  have h := finitePlaceResidueAction_of_arithmeticFrobeniusClass F v
    (finitePlaceArithmeticFrobeniusLift F v) (finitePlaceArithmeticFrobeniusLift_mk F v) x
  change numberFieldPlaceResidueHom F v (finitePlaceArithmeticFrobeniusLift F v) x =
    x ^ Fintype.card kres at h
  exact h.trans (congrArg (x ^ ·) hp)

/-- The prime-field hypothesis may be stated on the original prime ideal of
the number field. Its residue comparison is the canonical completion map. -/
theorem numberFieldPlaceResidueHom_arithmeticFrobenius_of_primeResidue
    (p : ℕ) [Fact p.Prime] (e : (𝓞 F ⧸ v.asIdeal) ≃+* ZMod p) (x : Lres) :
    numberFieldPlaceResidueHom F v (finitePlaceArithmeticFrobeniusLift F v) x = x ^ p := by
  let e₀ : (𝓞 F ⧸ v.asIdeal) ≃+* (localCompleteDVF Kloc).residueField :=
    finitePlaceIdealResidueEquivCompletion v
  let e₁ := localBaseResidueEquivDecompositionResidue Kloc
  exact numberFieldPlaceResidueHom_arithmeticFrobenius F v p ((e₀.trans e₁).symm.trans e) x

end AnabelianGeometry.WeightFiltration

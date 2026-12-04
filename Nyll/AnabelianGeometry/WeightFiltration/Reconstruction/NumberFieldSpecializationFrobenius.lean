/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.SpecializationGeneratorOuterAction
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.NumberFieldPlaceResidueAction

/-! # Arithmetic specialization at a chosen Frobenius -/

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain
open scoped NumberField NNReal
open ClassFieldTower.Martinet.Shafarevich ClassFieldTower.Sawin
open AlgebraicNumberTheory.Valuations LocalClassFieldTheory LocalFieldTheory
open RamificationTheory.HilbertRamification.ValuationSubring
open ProCGroups ProCGroups.Generation AnabelianGeometry.ArithmeticIsomorphisms

namespace AnabelianGeometry.WeightFiltration

variable (F : Type) [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))

local notation "vF" => NumberField.HeightOneSpectrum.adicAbv F v
local notation "hvF" => NumberField.HeightOneSpectrum.isNonarchimedean_adicAbv F v
local notation "Kloc" => AbsoluteValue.Completion (NumberField.HeightOneSpectrum.adicAbv F v)

local instance frobeniusPlaceValued : Valued Kloc NNReal := finitePlaceCompletionValued vF hvF
local instance frobeniusPlaceValuativeRel : ValuativeRel Kloc :=
  finitePlaceCompletionValuativeRel vF hvF
local instance frobeniusPlaceLocalField : IsNonarchimedeanLocalField Kloc :=
  finitePlaceNormCompletionIsNonarchimedeanLocalField F v

local notation "Dloc" => finitePlaceAbsoluteDecompositionGroup F v
local notation "Vloc" => localSeparableValuationSubring Kloc
local notation "kres" => decompositionResidueField Kloc Vloc
local notation "Lres" => selectedResidueField Vloc
local notation "Gres" => (Lres ≃ₐ[kres] Lres)

/-- The chosen original Frobenius has residue action generating the actual
residue Galois group. This uses its original local residue degree. -/
theorem numberFieldPlaceResidueHom_frobenius_topologicallyGenerates :
    TopologicallyGenerates
      ({numberFieldPlaceResidueHom F v (finitePlaceArithmeticFrobeniusLift F v)} : Set Gres) := by
  let e := residueAbsoluteFrobeniusEquivIn kres Lres
  let σ := numberFieldPlaceResidueHom F v (finitePlaceArithmeticFrobeniusLift F v)
  have hσ : e.symm σ = Multiplicative.ofAdd (1 : ClassFormation.ZHat) :=
    finitePlaceArithmeticFrobeniusLift_degree F v
  have h := topologicallyGenerates_continuousMulEquiv_image e
    ClassFormation.zHatOne_topologicallyGenerates
  rw [Set.image_singleton, ← hσ, e.apply_symm_apply] at h
  exact h

/-- At the given number-field place, an identification of the two geometric
kernels that intertwines the chosen Frobenius lifts extends uniquely over
the actual residue Galois group. -/
theorem existsUnique_residueArithmeticEquiv_of_numberFieldFrobenius
    {G H : Type*} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
    [IsTopologicalGroup G] [IsTopologicalGroup H] [CompactSpace G] [CompactSpace H] [T2Space H]
    (p : G →ₜ* Gres) (q : H →ₜ* Gres) (hp : Function.Surjective p)
    (hg : Subgroup.center p.ker = ⊥) (hh : Subgroup.center q.ker = ⊥)
    (e : p.ker ≃ₜ* q.ker) (g : G) (h : H)
    (hgLabel : p g = numberFieldPlaceResidueHom F v (finitePlaceArithmeticFrobeniusLift F v))
    (hhLabel : q h = numberFieldPlaceResidueHom F v (finitePlaceArithmeticFrobeniusLift F v))
    (he : ∀ x : p.ker, (e (MulAut.conjNormal g x) : H) = h * (e x : H) * h⁻¹) :
    ∃! E : OverQuotientEquiv p.toMonoidHom q.toMonoidHom, ∀ x : p.ker, E.val x = (e x : H) := by
  let : Algebra.IsAlgebraic kres Lres :=
    (decompositionResidueExtension_normal (K := Kloc) Vloc).toIsAlgebraic
  let : Algebra.IsIntegral kres Lres := Algebra.IsAlgebraic.isIntegral
  let : T2Space Gres := krullTopology_t2 (K := kres) (L := Lres)
  have hgen := numberFieldPlaceResidueHom_frobenius_topologicallyGenerates F v
  exact existsUnique_overQuotientEquiv_of_centerFree_kernels p q hp hg hh e
    (exists_outerCompatible_lift_of_generator p q e _ hgen g h hgLabel hhLabel he)

end AnabelianGeometry.WeightFiltration

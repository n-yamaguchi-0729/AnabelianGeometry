/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.SpecializationArithmeticEquivalence
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.NumberFieldPlaceResidueAction

/-! # Arithmetic specialization at an actual finite place of a number field -/

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain
open scoped NumberField NNReal
open ClassFieldTower.Martinet.Shafarevich ClassFieldTower.Sawin
open AlgebraicNumberTheory.Valuations LocalClassFieldTheory LocalFieldTheory
open RamificationTheory.HilbertRamification.ValuationSubring
open ProCGroups ProCGroups.ProC ProCGroups.Abelian
open AnabelianGeometry.ArithmeticIsomorphisms

namespace AnabelianGeometry.WeightFiltration

variable (F : Type) [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))

local notation "vF" => NumberField.HeightOneSpectrum.adicAbv F v
local notation "hvF" => NumberField.HeightOneSpectrum.isNonarchimedean_adicAbv F v
local notation "Kloc" => AbsoluteValue.Completion (NumberField.HeightOneSpectrum.adicAbv F v)

local instance specializationPlaceValued : Valued Kloc NNReal := finitePlaceCompletionValued vF hvF
local instance specializationPlaceValuativeRel : ValuativeRel Kloc :=
  finitePlaceCompletionValuativeRel vF hvF
local instance specializationPlaceLocalField : IsNonarchimedeanLocalField Kloc :=
  finitePlaceNormCompletionIsNonarchimedeanLocalField F v

local notation "Dloc" => finitePlaceAbsoluteDecompositionGroup F v
local notation "Vloc" => localSeparableValuationSubring Kloc
local notation "kres" => decompositionResidueField Kloc Vloc
local notation "Lres" => selectedResidueField Vloc
local notation "Gres" => (Lres ≃ₐ[kres] Lres)

variable {G H Δ : Type*} [Group G] [Group H] [Group Δ]
  [TopologicalSpace G] [TopologicalSpace H] [TopologicalSpace Δ]
  [IsTopologicalGroup G] [IsTopologicalGroup H] [IsTopologicalGroup Δ]
  [CompactSpace G] [CompactSpace H] [CompactSpace Δ]
  [T2Space G] [T2Space H] [T2Space Δ] [TotallyDisconnectedSpace Δ]

/-- The geometric specialization comparison extends over the actual residue
Galois group when it is equivariant for the selected original decomposition
place. The arithmetic labels come from the literal residue reduction. -/
theorem existsUnique_arithmeticEquiv_of_numberFieldPlace
    (p : G →ₜ* Gres) (q : H →ₜ* Gres) (hp : Function.Surjective p)
    (hg : Subgroup.center p.toMonoidHom.ker = ⊥) (hh : Subgroup.center q.toMonoidHom.ker = ⊥)
    (s : Δ →ₜ* p.toMonoidHom.ker) (t : Δ →ₜ* q.toMonoidHom.ker)
    (hs : Function.Surjective s) (ht : Function.Surjective t)
    (hker : (TopologicalAbelianization.map s).toMonoidHom.ker =
      (TopologicalAbelianization.map t).toMonoidHom.ker)
    (hsource : ∀ U : OpenNormalSubgroup Δ,
      (TopologicalAbelianization.map s).toMonoidHom.ker ≤
        (TopologicalAbelianization.map U.quotientProj).toMonoidHom.ker →
      s.toMonoidHom.ker ≤ (U : Subgroup Δ))
    (htarget : ∀ U : OpenNormalSubgroup Δ,
      (TopologicalAbelianization.map t).toMonoidHom.ker ≤
        (TopologicalAbelianization.map U.quotientProj).toMonoidHom.ker →
      t.toMonoidHom.ker ≤ (U : Subgroup Δ))
    (hdecomposition : ∀ δ : Dloc, ∃ (a : G) (b : H) (d : MulAut Δ),
      p a = numberFieldPlaceResidueHom F v δ ∧ q b = numberFieldPlaceResidueHom F v δ ∧
      (∀ x, s (d x) = MulAut.conjNormal a (s x)) ∧
      (∀ x, t (d x) = MulAut.conjNormal b (t x))) :
    ∃! E : OverQuotientEquiv p.toMonoidHom q.toMonoidHom,
      ∀ x : Δ, E.val (s x : G) = (t x : H) := by
  let : Algebra.IsAlgebraic kres Lres :=
    (decompositionResidueExtension_normal (K := Kloc) Vloc).toIsAlgebraic
  let : Algebra.IsIntegral kres Lres := Algebra.IsAlgebraic.isIntegral
  let : T2Space Gres := krullTopology_t2 (K := kres) (L := Lres)
  let ρ : Dloc → Gres := numberFieldPlaceResidueHom F v
  have hρ : Function.Surjective ρ := numberFieldPlaceResidueHom_surjective F v
  let lifts (σ : Gres) : Prop :=
    ∃ (a : G) (b : H) (d : MulAut Δ), p a = σ ∧ q b = σ ∧
      (∀ x, s (d x) = MulAut.conjNormal a (s x)) ∧
      (∀ x, t (d x) = MulAut.conjNormal b (t x))
  have hlifts : ∀ σ : Gres, lifts σ := (hρ.forall (p := lifts)).2 hdecomposition
  exact existsUnique_arithmeticEquiv_of_specialization (Q := Gres)
    p q hp hg hh s t hs ht hker hsource htarget hlifts

end AnabelianGeometry.WeightFiltration

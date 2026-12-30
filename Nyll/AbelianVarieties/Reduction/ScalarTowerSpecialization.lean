/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AbelianVarieties.Reduction.ValuationSpecialization
public import Nyll.AbelianVarieties.Geometry.AbelianSchemeBaseChange
public import Nyll.SchemeTheory.GroupSchemes.RelativeGroupLaw.TowerPointComparison

/-! # Reduction of algebraic points and Tate modules under base change -/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NeronModelInfra

namespace GoodReductionJacobian

universe u

variable {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
variable {X : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of R)}

/-- The abelian-scheme properties are preserved by changing the coefficient ring. -/
theorem AbelianSchemePropertyBundle.baseChange_algebra (hA : AbelianSchemePropertyBundle R f) :
    AbelianSchemePropertyBundle S (Limits.pullback.snd f (Spec.algebraMap R S)) := by
  let i := Spec.algebraMap R S
  have hGI : GeometricallyIntegral f :=
    (GeometricallyIntegral.iff_geometricallyIntegral_fiber f).mpr fun s ↦
      (abelianSchemePropertyBundle_fibreStr hA s).geometricallyIntegral
  let : GeometricallyConnected f := ⟨by
    intro K _ y Z fst snd h
    let : IsIntegral Z := hGI.geometrically_isIntegral y fst snd h
    infer_instance⟩
  exact ⟨⟨smooth_isStableUnderBaseChange.of_isPullback (IsPullback.of_hasPullback f i) hA.smooth,
    IsProper.isStableUnderBaseChange.of_isPullback (IsPullback.of_hasPullback f i) hA.proper,
    fun y ↦ (Limits.pullback.snd f i).isConnected_preimage_singleton y⟩,
    hA.hasGroupLaw.map fun G ↦ G.baseChange i⟩

namespace RelativeGroupLaw

variable {Ω : Type u} [Field Ω] (V : ValuationSubring Ω)
variable [Algebra S Ω] [Algebra R Ω] [IsScalarTower R S Ω]
variable [Algebra S V] [Algebra R V] [IsScalarTower R S V]
variable [IsScalarTower R V Ω] [IsScalarTower S V Ω]
variable [Algebra S (IsLocalRing.ResidueField V)] [Algebra R (IsLocalRing.ResidueField V)]
variable [IsScalarTower R S (IsLocalRing.ResidueField V)]
variable [IsScalarTower R V (IsLocalRing.ResidueField V)]
variable [IsScalarTower S V (IsLocalRing.ResidueField V)]
variable [IsProper f] (G : RelativeGroupLaw R f) (hc : G.IsCommutative)

local notation "ι" => Spec.algebraMap R S
local notation "Gₛ" => G.baseChange ι
local notation "hₛ" => IsCommutative.baseChange ι hc
local notation "κ" => IsLocalRing.ResidueField V

local instance : IsProper (baseChangeStr ι f) :=
  inferInstanceAs (IsProper (pullback.snd f ι))

/-- Changing the base of the group scheme commutes with the literal reduction
through a valuation ring of the common geometric coefficient field. -/
theorem valuationSpecialization_baseChangeOfTower (x : (Gₛ).AlgPoints hₛ Ω) :
    G.algPointsBaseChangeEquivOfTower (S := S) hc (valuationSpecialization V Gₛ hₛ x) =
      valuationSpecialization V G hc (G.algPointsBaseChangeEquivOfTower (S := S) hc x) := by
  let i := IsScalarTower.toAlgHom S V Ω
  let r := IsScalarTower.toAlgHom S V κ
  let eV := G.algPointsBaseChangeEquivOfTower (S := S) (T := V) hc
  let eΩ := G.algPointsBaseChangeEquivOfTower (S := S) (T := Ω) hc
  let eκ := G.algPointsBaseChangeEquivOfTower (S := S) (T := κ) hc
  let a := (valuationPointEquiv V Gₛ hₛ).symm x
  have ha : AlgPoints.map i a = x := (valuationPointEquiv V Gₛ hₛ).apply_symm_apply x
  have h₁ : valuationSpecialization V Gₛ hₛ x = AlgPoints.map r a :=
    (congrArg (valuationSpecialization V Gₛ hₛ) ha).symm.trans
      (valuationSpecialization_map V Gₛ hₛ a)
  have h₂ : eΩ x = AlgPoints.map (IsScalarTower.toAlgHom R V Ω) (eV a) :=
    (congrArg eΩ ha).symm.trans (G.algPointsBaseChangeEquivOfTower_map (S := S) hc i a)
  change eκ (valuationSpecialization V Gₛ hₛ x) = valuationSpecialization V G hc (eΩ x)
  rw [h₁, h₂, valuationSpecialization_map]
  exact G.algPointsBaseChangeEquivOfTower_map (S := S) hc r a

/-- The same valuation reduction square commutes at every Tate coordinate. -/
theorem valuationTateSpecialization_baseChangeOfTower (p : ℕ) [Fact p.Prime]
    (x : TateModule p ((Gₛ).AlgPoints hₛ Ω)) :
    TateModule.congr p (G.algPointsBaseChangeEquivOfTower (S := S) (T := κ) hc)
        (valuationTateSpecialization V Gₛ hₛ p x) =
      valuationTateSpecialization V G hc p
        (TateModule.congr p (G.algPointsBaseChangeEquivOfTower (S := S) (T := Ω) hc) x) := by
  apply Subtype.ext
  funext n
  exact valuationSpecialization_baseChangeOfTower V G hc ((x : ℕ → (Gₛ).AlgPoints hₛ Ω) n)

end RelativeGroupLaw

end GoodReductionJacobian

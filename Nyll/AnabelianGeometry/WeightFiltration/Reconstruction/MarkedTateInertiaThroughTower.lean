/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AbelianVarieties.Reduction.InertiaTateBaseChange
public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.OverQuotient.CoefficientProjection
public import Nyll.AnabelianGeometry.WeightFiltration.MarkedModels.AlignedConstantCoverKummerLabel
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.MarkedTateActionOnCoefficientMorphism
public import Nyll.EtaleFundamentalGroups.GeometricFiber.PointedPrimePowerMultiplicationTower

/-! # The original Tate coordinate intertwines valuation inertia through the tower -/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.FiniteEtale CategoryTheory CategoryTheory.Limits
open GoodReductionJacobian GoodReductionJacobian.RelativeGroupLaw ProCGroups ProCGroups.Abelian
open AnabelianGeometry.ArithmeticIsomorphisms AnabelianGeometry.WeightFiltration

namespace GoodReductionJacobian.RelativeGroupLaw.UnitMultiplication

variable {R E K Ω : Type} [CommRing R] [Field E] [Field K] [CharZero E] [CharZero K]
  [Algebra R E] [Algebra E K] [Algebra R K] [IsScalarTower R E K]
  [IsSepClosure E K] [IsSepClosed K] [Field Ω] [IsSepClosed Ω]
  [Algebra E Ω] [Algebra K Ω] [IsScalarTower E K Ω]
  {J : Scheme} {j : J ⟶ Spec (.of R)} [IsProper j] [Smooth j] [GeometricallyConnected j]
  (G : RelativeGroupLaw R j) (hc : G.IsCommutative) (p : ℕ) [Fact p.Prime]

local notation "bRE" => Spec.algebraMap R E
local notation "bEK" => Spec.algebraMap E K
local notation "bRK" => Spec.algebraMap R K
local notation "jE" => pullback.snd j bRE
local notation "gE" => RelativeGroupLaw.baseChange (Spec.algebraMap R E) G
local notation "hcE" => IsCommutative.baseChange (Spec.algebraMap R E) hc
local notation "eJ" => relativeGroupBaseChangeTowerIso (F := E) (K := K) (j := j)
local notation "swapJ" => pullbackSymmetry jE bEK
local notation "uEK" => relativeGroupBaseChangeTowerIteratedUnit (F := E) (K := K) G
local notation "uK" => relativeGroupBaseChangeTowerDirectUnit (K := K) G
local notation "uZ" => uEK ≫ Iso.hom swapJ

variable {X : Scheme} [CompactSpace X] [QuasiSeparatedSpace X]
  (s : X ⟶ Spec (.of E)) (aE : X ⟶ Limits.pullback j (Spec.algebraMap R E))
  (haE : aE ≫ Limits.pullback.snd j (Spec.algebraMap R E) = s)
  [ConnectedSpace (Limits.pullback (Spec.algebraMap E K) s : Scheme)]
  (y : Spec (.of Ω) ⟶ Limits.pullback (Spec.algebraMap E K) s)

local notation "q" => coefficientModelMapOver (K := K) s aE haE
local notation "z" => y ≫ pullback.snd bEK s

/-- The original arithmetic projection and the actual coefficient embedding
differ by conjugation. The same correction transports the Tate action. -/
theorem exists_originalPrimePowerTateHom_direct_inertia_of_tower_conjugateLabel
    (V : ValuationSubring K)
    (hcoef : y ≫ pullback.fst bEK s = ξ K Ω)
    (hbase : z ≫ s = ξ E Ω)
    (t : fiber (y ≫ q) ≅ fiber uZ)
    (a : pullback bEK s ⟶ pullback j bRK)
    (ha : q ≫ (Iso.inv swapJ ≫ Iso.hom eJ) = a) :
    let δ := coefficientProjectionConjugator E K Ω s z hbase
    ∃ β : fiber (y ≫ a) ≅ fiber uK, ∀ (d : V.inertiaSubgroup E) (γ : π₁ᵉᵗ(y)),
      ∃ γ' : π₁ᵉᵗ(y),
        geometricPrimaryGaloisAut E K s y p (δ * d.val.val * δ⁻¹)
          (AbelianProPQuotient.mk p (π₁ᵉᵗ(y)) γ) = AbelianProPQuotient.mk p (π₁ᵉᵗ(y)) γ' ∧
        (originalPrimePowerTateHom G hc p (β.conjAut (fundamentalGroupHom a y γ'))).toAdd =
          valuationInertiaTateRepresentation V G hc E p d
            (originalPrimePowerTateHom G hc p (β.conjAut (fundamentalGroupHom a y γ))).toAdd := by
  intro δ
  obtain ⟨β, hβ⟩ := exists_originalPrimePowerTateHom_direct_of_towerImage G hc p q a ha y t
  refine ⟨β, fun d γ ↦ ?_⟩
  have : IsProper (baseChangeStr bRE j) := inferInstanceAs (IsProper jE)
  have : Smooth (baseChangeStr bRE j) := inferInstanceAs (Smooth jE)
  have : GeometricallyConnected (baseChangeStr bRE j) :=
    inferInstanceAs (GeometricallyConnected jE)
  obtain ⟨γ', hg, hTate⟩ := originalPrimePowerTateHom_geometric_rep_over_conjugateLabel
    gE hcE p s aE haE y hcoef hbase t d.val.val γ
  refine ⟨γ', hg, ?_⟩
  rw [hβ γ', hβ γ]
  exact (congrArg (TateModule.congr p (G.algPointsBaseChangeEquivOfTower (S := E) hc))
    hTate).trans (valuationInertiaTateRepresentation_apply_baseChange G hc p V d _)

/-- The actual action on the pointed prime-power monodromy over the
coefficient field transports to valuation inertia on the original Tate
module of the relative Jacobian. -/
theorem exists_originalPrimePowerTateHom_direct_inertia_of_tower
    (V : ValuationSubring K)
    (hcoef : y ≫ pullback.fst bEK s = ξ K Ω)
    (hbase : z ≫ s = ξ E Ω)
    (halign : fieldFiberExtensionIso E K Ω ≪≫ (eqToIso (congrArg fiber hbase)).symm =
      ((nonempty_fiber_iso (z ≫ s) (ξ E K)).some).symm)
    (t : fiber (y ≫ q) ≅ fiber uZ)
    (a : pullback bEK s ⟶ pullback j bRK)
    (ha : q ≫ (Iso.inv swapJ ≫ Iso.hom eJ) = a) :
    ∃ β : fiber (y ≫ a) ≅ fiber uK, ∀ (d : V.inertiaSubgroup E) (γ : π₁ᵉᵗ(y)),
      ∃ γ' : π₁ᵉᵗ(y),
        geometricPrimaryGaloisAut E K s y p d.val.val
          (AbelianProPQuotient.mk p (π₁ᵉᵗ(y)) γ) = AbelianProPQuotient.mk p (π₁ᵉᵗ(y)) γ' ∧
        (originalPrimePowerTateHom G hc p (β.conjAut (fundamentalGroupHom a y γ'))).toAdd =
          valuationInertiaTateRepresentation V G hc E p d
            (originalPrimePowerTateHom G hc p (β.conjAut (fundamentalGroupHom a y γ))).toAdd := by
  obtain ⟨β, hβ⟩ := exists_originalPrimePowerTateHom_direct_inertia_of_tower_conjugateLabel
      G hc p s aE haE y V hcoef hbase t a ha
  refine ⟨β, fun d γ => ?_⟩
  have hδ := coefficientProjectionConjugator_eq_one_of_aligned E K Ω
    s z hbase halign
  have H := hβ d γ
  simpa only [hδ, _root_.one_mul, inv_one, _root_.mul_one] using H

end GoodReductionJacobian.RelativeGroupLaw.UnitMultiplication

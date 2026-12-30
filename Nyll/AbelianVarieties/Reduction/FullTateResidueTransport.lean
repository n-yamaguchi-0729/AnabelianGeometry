/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AbelianVarieties.Reduction.FullTateResidueReduction
public import Nyll.ProCGroups.Abelian.FullTateCoinvariantsTransport

/-!
# Transport of integral reduction by a generic Tate equivalence

An equivariant continuous comparison of the original generic Tate
modules determines the comparison on full residue Tate modules. It
commutes with every residue action and evaluates on the prescribed
generic representatives.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory NeronModelInfra ProCGroups
open ProCGroups.FullTateModule

namespace GoodReductionJacobian.RelativeGroupLaw

universe u

variable {R Ω : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [CharZero R]
variable (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K]
variable [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [Algebra K Ω] [Algebra.IsAlgebraic K Ω]
variable [Algebra R Ω] [IsScalarTower R K Ω]
variable (V : ValuationSubring Ω) [Algebra R V] [IsScalarTower R V Ω]
variable [Algebra R (IsLocalRing.ResidueField V)] [IsScalarTower R V (IsLocalRing.ResidueField V)]
variable [IsLocalHom (algebraMap R V)]
variable {p : ℕ} [Fact p.Prime] [Algebra ℤ_[p] R] [Module.IsTorsionFree ℤ_[p] R]
variable {J : Scheme.{u}} {f : J ⟶ Spec (CommRingCat.of R)}
variable (G : RelativeGroupLaw R f) (hc : G.IsCommutative)
variable (hm : ∀ n : ℕ+, IsFinite (G.schemeNsmul n) ∧ Flat (G.schemeNsmul n) ∧
  Surjective (G.schemeNsmul n))
variable (hp : p ≠ 2) (hun : IsLocalRing.maximalIdeal R = Ideal.span {(p : R)})

local notation "M" => G.AlgPoints hc Ω
local notation "N" => G.AlgPoints hc (IsLocalRing.ResidueField V)

/-- Action of a decomposition element on the original generic points. -/
def decompositionPointAction (d : V.decompositionSubgroup K) : M →+ M :=
  AlgPoints.map ((d : Ω ≃ₐ[K] Ω).restrictScalars R).toAlgHom

/-- Reduction intertwines the action of a decomposition element with
the action of its actual residue automorphism. -/
theorem fullTateReduction_decomposition (d : V.decompositionSubgroup K)
    (x : FullTateModule M) :
    fullTateReduction K V G hc hm hp hun
        (FullTateModule.map (decompositionPointAction K V G hc d) x) =
      FullTateModule.map (AlgPoints.map (decompositionResidueHom R K V d))
        (fullTateReduction K V G hc hm hp hun x) :=
  fullTateInertiaEquiv_decomposition K V G hc hm hp hun d x

variable {J' : Scheme.{u}} {f' : J' ⟶ Spec (CommRingCat.of R)}
variable (G' : RelativeGroupLaw R f') (hc' : G'.IsCommutative)
variable (hm' : ∀ n : ℕ+, IsFinite (G'.schemeNsmul n) ∧ Flat (G'.schemeNsmul n) ∧
  Surjective (G'.schemeNsmul n))
variable (e : FullTateModule (G.AlgPoints hc Ω) ≃ₜ+ FullTateModule (G'.AlgPoints hc' Ω))
variable (he : ∀ (d : V.decompositionSubgroup K) x,
  e (FullTateModule.map (decompositionPointAction K V G hc d) x) =
    FullTateModule.map (decompositionPointAction K V G' hc' d) (e x))

local notation "N'" => G'.AlgPoints hc' (IsLocalRing.ResidueField V)

/-- The comparison on the full integral residue Tate modules induced by
the specified comparison at the generic fibre. -/
def fullTateResidueCongr : FullTateModule N ≃ₜ+ FullTateModule N' :=
  let σ := fun d : V.inertiaSubgroup K => decompositionPointAction K V G hc d.val
  let τ := fun d : V.inertiaSubgroup K => decompositionPointAction K V G' hc' d.val
  let a := fullTateInertiaEquiv K V G hc hm hp hun
  let b := fullTateInertiaEquiv K V G' hc' hm' hp hun
  (a.symm.trans (coinvariantsCongr σ τ e (fun d => he d.val))).trans b

/-- The integral residue comparison acts on any generic representative
by the given generic Tate equivalence. -/
theorem fullTateResidueCongr_reduction (x : FullTateModule M) :
    fullTateResidueCongr K V G hc hm hp hun G' hc' hm' e he
        (fullTateReduction K V G hc hm hp hun x) =
      fullTateReduction K V G' hc' hm' hp hun (e x) := by
  let σ := fun d : V.inertiaSubgroup K => decompositionPointAction K V G hc d.val
  let τ := fun d : V.inertiaSubgroup K => decompositionPointAction K V G' hc' d.val
  let a := fullTateInertiaEquiv K V G hc hm hp hun
  let b := fullTateInertiaEquiv K V G' hc' hm' hp hun
  let q := QuotientAddGroup.mk' (closedDifferences σ)
  exact congrArg (fun z => b (coinvariantsCongr σ τ e (fun d => he d.val) z))
    (a.symm_apply_apply (q x))

/-- In particular the residue comparison is equivariant for every
Frobenius lift and all its powers. -/
theorem fullTateResidueCongr_decomposition (d : V.decompositionSubgroup K)
    (y : FullTateModule N) :
    let E := fullTateResidueCongr K V G hc hm hp hun G' hc' hm' e he
    let r := decompositionResidueHom R K V d
    E (FullTateModule.map (AlgPoints.map r) y) =
      FullTateModule.map (AlgPoints.map r) (E y) := by
  intro E r
  obtain ⟨x, rfl⟩ := fullTateReduction_surjective K V G hc hm hp hun y
  have h := fullTateResidueCongr_reduction K V G hc hm hp hun G' hc' hm' e he
  unfold E r
  rw [← fullTateReduction_decomposition, h, h, he, fullTateReduction_decomposition]

end GoodReductionJacobian.RelativeGroupLaw

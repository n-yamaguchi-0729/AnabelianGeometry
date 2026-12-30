/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AbelianVarieties.Reduction.FullTateResidueTransport
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.FullTateArithmeticSubgroup
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.FullTateResidueConnecting
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.FullTateResidueDegree

/-!
# Integral arithmetic coinvariants over each unramified degree

The original decomposition subgroup fixing a degree-n field has full
Tate coinvariants equal to the integral cokernel of Fⁿ − 1 on the special
fibre. The comparison is literal reduction on generic representatives.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory NeronModelInfra GoodReductionJacobian ProCGroups
open GoodReductionJacobian.RelativeGroupLaw ProCGroups.FullTateModule

namespace AnabelianGeometry.WeightFiltration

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

variable (E : Type u) [Field E] [Algebra E (IsLocalRing.ResidueField V)]

/-- Closed differences for the whole decomposition subgroup fixing E. -/
def fullTateArithmeticDifferences : AddSubgroup (FullTateModule M) :=
  closedDifferences fun a : residueFixingDecomposition K V E =>
    decompositionPointAction K V G hc a.val

variable (k : Type u) [Field k] [Fintype k] [Algebra R k]
variable [Algebra k (IsLocalRing.ResidueField V)]
variable [IsScalarTower R k (IsLocalRing.ResidueField V)]
variable [Algebra.IsAlgebraic k (IsLocalRing.ResidueField V)]
variable [IsAlgClosed (IsLocalRing.ResidueField V)]
variable [Finite E] [Algebra k E] [IsScalarTower k E (IsLocalRing.ResidueField V)]
variable [LocallyOfFiniteType f] [CompactSpace J]
variable (n : ℕ+) (hn : Module.finrank k E = (n : ℕ))
variable (d : V.decompositionSubgroup K)
variable (hd : ∀ z : IsLocalRing.ResidueField V,
  d • z = FiniteField.frobeniusAlgEquivOfAlgebraic k (IsLocalRing.ResidueField V) z)

local notation "κ" => IsLocalRing.ResidueField V
local notation "D" => frobeniusDifference (residuePointFrobenius k κ G hc) (n : ℕ)

include hn hd in
/-- All arithmetic differences are detected by the single operator Fⁿ − 1.
This equality is on the original integral Tate module. -/
theorem fullTateArithmeticDifferences_eq :
    fullTateArithmeticDifferences K V G hc E =
      (FullTateModule.map D).range.comap (fullTateReduction K V G hc hm hp hun) := by
  let σ := fun a : residueFixingDecomposition K V E =>
    decompositionPointAction K V G hc a.val
  let τ := fun a : residueFixingDecomposition K V E =>
    AlgPoints.map (L := G) (hc := hc) (decompositionResidueHom R K V a.val)
  have : Finite (D).ker := finite_residuePointFrobenius_ker k κ G hc n n.ne_zero
  have (m : ℕ+) : Finite (torsionLevel N m) :=
    finite_torsionLevel_of_schemeNsmul κ G hc m (hm m).1
  refine closedDifferences_eq_comap_of_fixed_ker D (divisible_residuePoints κ G hc hm)
    σ τ (fullTateReduction K V G hc hm hp hun)
    (continuous_fullTateReduction K V G hc hm hp hun)
    (fullTateReduction_surjective K V G hc hm hp hun) ?_ ?_ ?_ ?_ ?_
  · rw [fullTateReduction_ker]
    exact closedDifferences_mono _ σ (fun i =>
      ⟨⟨i.val, inertia_le_residueFixingDecomposition K V E i.property⟩, rfl⟩)
  · exact fun a => fullTateReduction_decomposition K V G hc hm hp hun a.val
  · exact fun a => residuePointDifference_commutes k κ G hc n
      (decompositionResidueHom R K V a.val)
  · exact fun a => residuePointDifference_fixed k κ G hc n
      (decompositionResidueHom R K V a.val) E hn a.property
  · let a : residueFixingDecomposition K V E :=
      ⟨d ^ (n : ℕ), decompositionFrobenius_pow_mem K V E k d hd n hn⟩
    refine ⟨a, fun x => ?_⟩
    change AlgPoints.map (decompositionResidueHom R K V (d ^ (n : ℕ))) x - x = D x
    unfold frobeniusDifference
    rw [residuePointFrobenius_pow, decompositionResidueHom_frobenius_pow K V k d hd]
    rfl

include hn hd in
/-- The degree-n comparison of coinvariants evaluates on the original
generic representatives by the full integral reduction map. -/
theorem exists_fullTateArithmeticEquiv :
    ∃ e : FullTateModule M ⧸ fullTateArithmeticDifferences K V G hc E ≃+
        FullTateModule N ⧸ (FullTateModule.map D).range,
      ∀ x, e (QuotientAddGroup.mk' _ x) =
        QuotientAddGroup.mk' _ (fullTateReduction K V G hc hm hp hun x) :=
  exists_coinvariantsEquiv_of_comap D
    (fun a : residueFixingDecomposition K V E => decompositionPointAction K V G hc a.val)
    (fullTateReduction K V G hc hm hp hun) (fullTateReduction_surjective K V G hc hm hp hun)
    (fullTateArithmeticDifferences_eq K V G hc hm hp hun E k n hn d hd)

end AnabelianGeometry.WeightFiltration

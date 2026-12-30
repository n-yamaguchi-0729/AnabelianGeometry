/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AbelianVarieties.Reduction.FullTateInertiaFrobenius
public import Nyll.SchemeTheory.RingTheory.FieldExtensions.FiniteFrobeniusFixed

/-!
# The decomposition subgroup fixing a finite residue extension

Inside the original decomposition group we use precisely the elements
acting trivially on the specified finite field. This subgroup contains
inertia and the degree power of the chosen arithmetic Frobenius lift.
-/

@[expose] public section

noncomputable section

open GoodReductionJacobian.RelativeGroupLaw

namespace AnabelianGeometry.WeightFiltration

universe u

variable (K : Type u) [Field K] {Ω : Type u} [Field Ω] [Algebra K Ω]
variable (V : ValuationSubring Ω) (E : Type u) [Field E]
variable [Algebra E (IsLocalRing.ResidueField V)]

local notation "κ" => IsLocalRing.ResidueField V

/-- The arithmetic subgroup for a finite residue extension inside the
chosen geometric residue field. -/
def residueFixingDecomposition : Subgroup (V.decompositionSubgroup K) where
  carrier := {d | ∀ z : E, d • algebraMap E κ z = algebraMap E κ z}
  mul_mem' := by
    intro d e hd he z
    rw [mul_smul, he, hd]
  one_mem' := fun _ => one_smul _ _
  inv_mem' := by
    intro d hd z
    exact inv_smul_eq_iff.mpr (hd z).symm

/-- Inertia fixes each residue extension pointwise. -/
theorem inertia_le_residueFixingDecomposition :
    V.inertiaSubgroup K ≤ residueFixingDecomposition K V E := by
  intro d hd z
  rw [ValuationSubring.inertiaSubgroup, MonoidHom.mem_ker] at hd
  exact DFunLike.congr_fun hd (algebraMap E κ z)

variable (k : Type u) [Field k] [Fintype k] [Algebra k (IsLocalRing.ResidueField V)]
variable [Algebra.IsAlgebraic k (IsLocalRing.ResidueField V)]
variable (d : V.decompositionSubgroup K)
variable (hd : ∀ z : IsLocalRing.ResidueField V,
  d • z = FiniteField.frobeniusAlgEquivOfAlgebraic k (IsLocalRing.ResidueField V) z)

local notation "σ" => FiniteField.frobeniusAlgEquivOfAlgebraic k κ

include hd in
/-- A power of the chosen lift has the corresponding residue action. -/
theorem decompositionFrobenius_pow_apply (n : ℕ) (z : κ) :
    (d ^ n) • z = (σ ^ n) z := by
  induction n with
  | zero => rw [pow_zero, pow_zero, one_smul, AlgEquiv.one_apply]
  | succ n ih =>
    rw [pow_succ', mul_smul, ih, hd, pow_succ', AlgEquiv.mul_apply]

include hd in
/-- The arithmetic subgroup contains the degree power of any lift. -/
theorem decompositionFrobenius_pow_mem [Finite E] [Algebra k E]
    [IsScalarTower k E (IsLocalRing.ResidueField V)] (n : ℕ) (hn : Module.finrank k E = n) :
    d ^ n ∈ residueFixingDecomposition K V E := by
  intro z
  rw [decompositionFrobenius_pow_apply K V k d hd]
  exact (FiniteField.mem_range_algebraMap_iff_frobenius_pow_fixed k E κ n hn _).mp ⟨z, rfl⟩

variable {R : Type u} [CommRing R] [Algebra R K] [Algebra R Ω] [IsScalarTower R K Ω]
variable [Algebra R V] [IsScalarTower R V Ω] [Algebra R (IsLocalRing.ResidueField V)]
variable [IsScalarTower R V (IsLocalRing.ResidueField V)]
variable [Algebra R k] [IsScalarTower R k (IsLocalRing.ResidueField V)]

include hd in
/-- The equality on points of the field is the equality of the original
coefficient homomorphisms used for reduction. -/
theorem decompositionResidueHom_frobenius_pow (n : ℕ) :
    decompositionResidueHom R K V (d ^ n) = ((σ ^ n).restrictScalars R).toAlgHom :=
  AlgHom.ext (decompositionFrobenius_pow_apply K V k d hd n)

end AnabelianGeometry.WeightFiltration

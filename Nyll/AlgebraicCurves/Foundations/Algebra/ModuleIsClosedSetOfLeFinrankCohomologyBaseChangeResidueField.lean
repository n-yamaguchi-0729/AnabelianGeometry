/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.RingTheory.Spectrum.Prime.FreeLocus
public import Mathlib.Algebra.Module.FinitePresentation
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Nyll.AlgebraicCurves.Cohomology.Cech.BaseChange.CoherentBaseChangeFibreH0FamilyIsClosedSetOfLeH0

/-! # Local upper bounds for fibre cohomology -/

@[expose] public section

universe u

open CategoryTheory AlgebraicGeometry
open scoped Topology

private theorem closedJump {X : Type*} [TopologicalSpace X] (a b c ρ : X → ℕ)
    (ha : ∀ n, IsClosed {x | n ≤ a x}) (hb : ∀ n, IsClosed {x | n ≤ b x})
    (hρ : IsLocallyConstant ρ) (hc : ∀ x, c x + a x = ρ x) (r : ℕ) :
    IsClosed {x | r + c x ≤ b x} := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro x hx
  change ¬ r + c x ≤ b x at hx
  have na := (ha (a x + 1)).isOpen_compl.mem_nhds
    (show x ∈ {y | a x + 1 ≤ a y}ᶜ from Nat.not_succ_le_self _)
  have nb := (hb (b x + 1)).isOpen_compl.mem_nhds
    (show x ∈ {y | b x + 1 ≤ b y}ᶜ from Nat.not_succ_le_self _)
  have fixed := (hρ.isOpen_fiber (ρ x)).mem_nhds (show x ∈ {y | ρ y = ρ x} from rfl)
  apply Filter.mem_of_superset (Filter.inter_mem (Filter.inter_mem na nb) fixed)
  rintro y ⟨⟨(u : ¬ a x + 1 ≤ a y), (v : ¬ b x + 1 ≤ b y)⟩, (e : ρ y = ρ x)⟩
  change ¬ r + c y ≤ b y
  have := hc y
  have h := hc x
  omega

theorem Module.isClosed_setOf_le_finrank_cohomology_baseChange_residueField_of_projective
    {R : Type u} [CommRing R] [IsNoetherianRing R]
    (K : ℕ → Type u) [∀ i, AddCommGroup (K i)] [∀ i, Module R (K i)]
    [∀ i, Module.Finite R (K i)] [∀ i, Module.Projective R (K i)]
    (δ : ∀ i, K i →ₗ[R] K (i + 1)) (hδδ : ∀ i, δ (i + 1) ∘ₗ δ i = 0) (r : ℕ) :
    IsClosed {q : PrimeSpectrum R | r ≤ Module.finrank q.asIdeal.ResidueField
        ↥(LinearMap.ker ((δ 0).baseChange q.asIdeal.ResidueField))} ∧
      ∀ i : ℕ, IsClosed {q : PrimeSpectrum R |
        r + Module.finrank q.asIdeal.ResidueField
            ↥((LinearMap.range ((δ i).baseChange q.asIdeal.ResidueField)).comap
              (LinearMap.ker ((δ (i + 1)).baseChange q.asIdeal.ResidueField)).subtype) ≤
          Module.finrank q.asIdeal.ResidueField
            ↥(LinearMap.ker ((δ (i + 1)).baseChange q.asIdeal.ResidueField))} := by
  have jump (i n : ℕ) : IsClosed {q : PrimeSpectrum R | n ≤
      Module.finrank q.asIdeal.ResidueField (LinearMap.ker
        ((δ i).baseChange q.asIdeal.ResidueField))} :=
    TwoChartCech.isClosed_setOf_le_finrank_ker_baseChange (δ i) (𝟙 (Spec (.of R))) n
  refine ⟨jump 0 r, fun i => ?_⟩
  have : Module.FinitePresentation R (K i) := Module.finitePresentation_of_projective R (K i)
  refine closedJump _ _ _ (Module.rankAtStalk (R := R) (K i)) (jump i) (jump (i + 1))
    Module.isLocallyConstant_rankAtStalk ?_ r
  intro q
  have sub : LinearMap.range ((δ i).baseChange q.asIdeal.ResidueField) ≤
      LinearMap.ker ((δ (i + 1)).baseChange q.asIdeal.ResidueField) := by
    rw [LinearMap.range_le_ker_iff, ← LinearMap.baseChange_comp, hδδ, LinearMap.baseChange_zero]
  rw [(Submodule.comapSubtypeEquivOfLe sub).finrank_eq, Module.rankAtStalk_eq]
  exact LinearMap.finrank_range_add_finrank_ker _

module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Mathlib.NumberTheory.Cyclotomic.CyclotomicCharacter
public import Nyll.EtaleFundamentalGroups.Inertia.PrimaryRootsPadicParameter
public import Nyll.EtaleFundamentalGroups.Inertia.PrimeToRootsPadicAction
public import Nyll.ProCGroups.Completion.PadicPowerRange
public import Nyll.ProCGroups.Completion.PadicPowers

/-! # Cyclotomic type and normal terminality

Definition 5.3 of Naganori Yamaguchi, *Metabelian geometry over hyperbolic curves*.
The geometric subgroup is the literal kernel of the arithmetic projection.
-/

@[expose] public section

noncomputable section

open ProCGroups ProCGroups.Completion ProCGroups.ProC EtaleFundamentalGroups.Inertia

namespace AnabelianGeometry.CuspidalInertia

variable {G : Type*} [Group G]

/-- A subgroup is normally terminal if its normalizer is itself. -/
def IsNormallyTerminal (I : Subgroup G) : Prop :=
  Subgroup.normalizer (I : Set G) = I

/-- The terminality step of Proposition 5.4. A normally terminal subgroup
contained in a commutative subgroup already equals that subgroup. -/
theorem eq_of_isNormallyTerminal_of_le_commutative {I J : Subgroup G}
    (hI : IsNormallyTerminal I) (hIJ : I ≤ J)
    (hJ : ∀ a ∈ J, ∀ b ∈ J, a * b = b * a) : I = J := by
  apply le_antisymm hIJ
  intro g hg
  rw [← hI]
  apply Subgroup.centralizer_le_normalizer
  exact Subgroup.mem_centralizer_iff.mpr fun x hx => hJ x (hIJ hx) g hg

variable {k κ : Type*} [Field k] [Field κ] [Algebra k κ]
variable {E : Type*} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
variable [TopologicalSpace Gal(κ/k)]

/-- A closed geometric subgroup is of cyclotomic type if its full arithmetic
normalizer has open Galois image and acts by the `p`-adic cyclotomic character.
The paper applies this predicate to nontrivial procyclic subgroups. -/
def IsCyclotomicType (p : ℕ) [Fact p.Prime] (π : E →ₜ* Gal(κ/k))
    [CompactSpace π.toMonoidHom.ker] [T2Space π.toMonoidHom.ker]
    [TotallyDisconnectedSpace π.toMonoidHom.ker]
    (hP : HasOpenNormalBasisInClass (FiniteGroupClass.pGroup p) π.toMonoidHom.ker)
    (I : ClosedSubgroup π.toMonoidHom.ker) : Prop :=
  let J := (I : Subgroup π.toMonoidHom.ker).map π.toMonoidHom.ker.subtype
  let N := Subgroup.normalizer (J : Set E)
  IsOpen (N.map π.toMonoidHom : Set Gal(κ/k)) ∧
    ∀ γ ∈ N, ∀ z ∈ I,
      γ * (z : E) * γ⁻¹ =
        (padicPowerHom p hP z (Multiplicative.ofAdd
          (cyclotomicCharacter κ p (π γ).toRingEquiv : ℤ_[p])) : E)

variable [CharZero κ] [IsAlgClosed κ]

/-- The full roots system continuously parametrizes any closed cyclic
subgroup of a pro-`p` geometric kernel. This uses the primary quotient
of the same roots system used in the étale covering constructions. -/
theorem exists_rootsParameter_of_closedZpowers
    (p : ℕ) [Fact p.Prime]
    {P : Type*} [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
    [CompactSpace P] [T2Space P] [TotallyDisconnectedSpace P]
    (hP : HasOpenNormalBasisInClass (FiniteGroupClass.pGroup p) P) (z : P) :
    ∃ ψ : (primeToRootsSystem κ κ).inverseLimit →ₜ* P,
      ψ.toMonoidHom.range = (Subgroup.zpowers z).topologicalClosure := by
  let R := (primeToRootsSystem κ κ).inverseLimit
  let N := proCResidualCore (FiniteGroupClass.pGroup p) R
  let q : R →ₜ* R ⧸ N := ⟨QuotientGroup.mk' N, QuotientGroup.continuous_mk⟩
  obtain ⟨e⟩ := exists_primaryRoots_padic_equiv κ κ p
  let f := padicPowerHom p hP z
  let b := (ContinuousMonoidHom.ofClass e.symm).comp q
  have hb : Function.Surjective b := e.symm.surjective.comp
    (QuotientGroup.mk'_surjective N)
  refine ⟨f.comp b, ?_⟩
  rw [← padicPowerHom_range_eq_closure_zpowers p hP z]
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    exact ⟨b x, rfl⟩
  · rintro _ ⟨x, rfl⟩
    obtain ⟨t, rfl⟩ := hb x
    exact ⟨t, rfl⟩

/-- The p-adic normalizer condition is equivalent to the original action on
a surjective roots parametrization. The roots action is the one induced by
the literal arithmetic Galois label. -/
theorem isCyclotomicType_iff_roots_action
    (p : ℕ) [Fact p.Prime] (π : E →ₜ* Gal(κ/k))
    [CompactSpace π.toMonoidHom.ker] [T2Space π.toMonoidHom.ker]
    [TotallyDisconnectedSpace π.toMonoidHom.ker]
    (hP : HasOpenNormalBasisInClass (FiniteGroupClass.pGroup p) π.toMonoidHom.ker)
    (I : ClosedSubgroup π.toMonoidHom.ker)
    (ψ : (primeToRootsSystem κ κ).inverseLimit →ₜ* π.toMonoidHom.ker)
    (hψ : ψ.toMonoidHom.range = (I : Subgroup π.toMonoidHom.ker)) :
    let N := Subgroup.normalizer
      ((I : Subgroup π.toMonoidHom.ker).map π.toMonoidHom.ker.subtype : Set E)
    IsCyclotomicType p π hP I ↔
      IsOpen (N.map π.toMonoidHom : Set Gal(κ/k)) ∧
        ∀ γ ∈ N, ∀ t,
          (ψ (primeToRootsCoefficientMap κ κ (π γ).toRingHom t) : E) =
            γ * (ψ t : E) * γ⁻¹ := by
  intro N
  change (_ ∧ _) ↔ (_ ∧ _)
  apply and_congr Iff.rfl
  constructor
  · intro h γ hγ t
    have ht : ψ t ∈ I := by
      change ψ t ∈ (I : Subgroup π.toMonoidHom.ker)
      rw [← hψ]
      exact ⟨t, rfl⟩
    rw [primeToRoots_coefficient_eq_padicPower κ κ p hP ψ]
    exact (h γ hγ (ψ t) ht).symm
  · intro h γ hγ z hz
    obtain ⟨t, rfl⟩ : z ∈ ψ.toMonoidHom.range := by
      rw [hψ]
      exact hz
    have heq := h γ hγ t
    rw [primeToRoots_coefficient_eq_padicPower κ κ p hP ψ] at heq
    exact heq.symm

end AnabelianGeometry.CuspidalInertia

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AbelianVarieties.Reduction.FullTateInertiaFrobenius
public import Nyll.AbelianVarieties.Reduction.TorsionValuationReductionPrimeTo

/-!
# The full Tate reduction map on representatives

The continuous inertia comparison yields a surjection on the original
Tate modules. Its finite-level maps are literally the original valuation
reductions on multiplication kernels. Invertible levels recover the
prime-to-p equivalences also for nonproper group schemes.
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
local notation "Nₛ" => G.AlgPoints hc (IsLocalRing.ResidueField V)

/-- Integral reduction on the full generic Tate module. -/
def fullTateReduction : FullTateModule M →+ FullTateModule Nₛ :=
  (fullTateInertiaEquiv K V G hc hm hp hun).toAddEquiv.toAddMonoidHom.comp
    (QuotientAddGroup.mk' (fullTateInertiaDifferences G hc K V))

/-- Continuity for the original inverse-limit topologies. -/
theorem continuous_fullTateReduction :
    Continuous (fullTateReduction K V G hc hm hp hun) :=
  (fullTateInertiaEquiv K V G hc hm hp hun).continuous.comp
    (QuotientAddGroup.continuous_mk (N := fullTateInertiaDifferences G hc K V))

/-- The reduction is surjective before any prime is discarded. -/
theorem fullTateReduction_surjective :
    Function.Surjective (fullTateReduction K V G hc hm hp hun) :=
  (fullTateInertiaEquiv K V G hc hm hp hun).surjective.comp
    (QuotientAddGroup.mk'_surjective (fullTateInertiaDifferences G hc K V))

/-- The closed inertia-difference subgroup is exactly the kernel of reduction. -/
theorem fullTateReduction_ker :
    (fullTateReduction K V G hc hm hp hun).ker = fullTateInertiaDifferences G hc K V := by
  ext x
  let e := fullTateInertiaEquiv K V G hc hm hp hun
  change e (QuotientAddGroup.mk' (fullTateInertiaDifferences G hc K V) x) = 0 ↔ _
  rw [← map_zero e, e.injective.eq_iff]
  exact QuotientAddGroup.eq_zero_iff _

/-- At every finite level one recovers the valuation reduction on actual torsion. -/
theorem projection_fullTateReduction (n : ℕ+) [IsFinite (G.schemeKerStr n)]
    (x : FullTateModule M) :
    projection Nₛ n (fullTateReduction K V G hc hm hp hun x) =
      torsionValuationReduction V G hc n (projection M n x) := by
  obtain ⟨z, hz, he⟩ := fullTateInertiaEquiv_mk_projection K V G hc hm hp hun x n
  rw [← hz, torsionValuationReduction_map]
  exact he

/-- In particular, away from the residue characteristic the evaluated
map is the actual specialization isomorphism on the original n-torsion. -/
theorem projection_fullTateReduction_of_isUnit [LocallyOfFiniteType f]
    (n : ℕ+) [IsFinite (G.schemeKerStr n)] [Flat (G.schemeKerStr n)]
    (hn : IsUnit ((n : ℕ) : R)) (x : FullTateModule M) :
    projection Nₛ n (fullTateReduction K V G hc hm hp hun x) =
      torsionValuationReductionEquiv V G hc n hn (projection M n x) :=
  projection_fullTateReduction K V G hc hm hp hun n x

end GoodReductionJacobian.RelativeGroupLaw

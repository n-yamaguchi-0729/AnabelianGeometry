/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.PadicArithmeticPlace
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.FullTateArithmeticCoinvariants
public import Nyll.SchemeTheory.RingTheory.FieldExtensions.FiniteIntermediateFieldDegree
public import Mathlib.RingTheory.Finiteness.Cardinality

/-!
# The integral connecting isomorphism at a p-adic place

For every degree, choose its actual unramified residue extension in the
given geometric field. The map identifies the Fⁿ-fixed points of the
original group with coinvariants of the generic full Tate module. The
division formula determines its sign on the original representatives.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory GoodReductionJacobian ProCGroups
open GoodReductionJacobian.RelativeGroupLaw ProCGroups.FullTateModule
open IsLocalRing LocalClassFieldTheory

namespace AnabelianGeometry.WeightFiltration

variable {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
variable {Ω : Type} [Field Ω] [CharZero Ω] [IsAlgClosed Ω]
variable [Algebra ℚ_[p] Ω] [Algebra.IsAlgebraic ℚ_[p] Ω]
variable [Algebra ℤ_[p] Ω] [IsScalarTower ℤ_[p] ℚ_[p] Ω]
variable (V : ValuationSubring Ω) [Algebra ℤ_[p] V] [IsScalarTower ℤ_[p] V Ω]
variable [Algebra ℤ_[p] (ResidueField V)] [IsScalarTower ℤ_[p] V (ResidueField V)]
variable [IsLocalHom (algebraMap ℤ_[p] V)]
variable (k : Type) [Field k] [Fintype k] [Algebra ℤ_[p] k]
variable [Algebra k (ResidueField V)] [IsScalarTower ℤ_[p] k (ResidueField V)]
variable [Algebra.IsAlgebraic k (ResidueField V)] [IsAlgClosed (ResidueField V)]
variable (d : V.decompositionSubgroup ℚ_[p])
variable (hd : ∀ z : ResidueField V, d • z =
  FiniteField.frobeniusAlgEquivOfAlgebraic k (ResidueField V) z)
variable {J : Scheme.{0}} {f : J ⟶ Spec (CommRingCat.of ℤ_[p])}
variable (G : RelativeGroupLaw ℤ_[p] f) (hc : G.IsCommutative)
variable (hm : ∀ n : ℕ+, IsFinite (G.schemeNsmul n) ∧ Flat (G.schemeNsmul n) ∧
  Surjective (G.schemeNsmul n))
variable [LocallyOfFiniteType f] [CompactSpace J]

local notation "κ" => ResidueField V
local notation "M" => G.AlgPoints hc Ω
local notation "N" => G.AlgPoints hc κ

include hd in
/-- In positive degree n the actual connecting class in arithmetic
coinvariants is computed by dividing Fⁿ − 1 on an integral Tate lift. -/
theorem exists_padicArithmeticConnecting (n : ℕ+) :
    let D := frobeniusDifference (residuePointFrobenius k κ G hc) (n : ℕ)
    let r := fullTateReduction ℚ_[p] V G hc hm hp PadicInt.maximalIdeal_eq_span_p
    ∃ E : IntermediateField k κ, Finite E ∧ Module.finrank k E = (n : ℕ) ∧
      ∃ δ : D.ker ≃+ FullTateModule M ⧸ fullTateArithmeticDifferences ℚ_[p] V G hc (↥E),
        ∀ (z : D.ker) (m : ℕ+) (u : FullTateModule N) (x : FullTateModule M),
          evaluation N m u = z.val → FullTateModule.map D u = (m : ℕ) • r x →
            δ z = QuotientAddGroup.mk' _ x := by
  intro D r
  have : NeZero (n : ℕ) := ⟨n.ne_zero⟩
  let E := finiteResidueGaloisIntermediateFieldIn k κ (n : ℕ)
  have : Finite E := Module.finite_of_finite k
  have hE : Module.finrank k E = (n : ℕ) := finrank_finiteResidueGaloisIntermediateFieldIn k κ n
  obtain ⟨e, he⟩ := exists_fullTateArithmeticEquiv ℚ_[p] V G hc hm hp
    PadicInt.maximalIdeal_eq_span_p (↥E) k n hE d hd
  let q := residueConnectingEquiv κ G hc hm k n
  refine ⟨E, inferInstance, hE, q.trans e.symm, ?_⟩
  intro z m u x hu hx
  apply e.injective
  change e (e.symm (q z)) = _
  rw [e.apply_symm_apply, he]
  exact residueConnectingEquiv_apply κ G hc hm k n z m u (r x) hu hx

end AnabelianGeometry.WeightFiltration

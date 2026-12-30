/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.FullTateResiduePoints
public import Nyll.AbelianVarieties.Reduction.FullTateInertiaReduction
public import Nyll.ProCGroups.Abelian.FullTateDivisionSheets
public import Nyll.SchemeTheory.Affine.FiniteSchemeAlgebra

/-!
# Integral connecting classes at the special fibre

Finiteness and surjectivity of the multiplication maps give finite torsion
and divisibility on geometric residue points. The connecting isomorphism
therefore applies at every positive degree, including the residue prime.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory GoodReductionJacobian
open GoodReductionJacobian.RelativeGroupLaw ProCGroups ProCGroups.FullTateModule

namespace AnabelianGeometry.WeightFiltration

universe u

variable {R : Type u} [CommRing R] (Ω : Type u) [Field Ω] [Algebra R Ω]
variable {J : Scheme.{u}} {f : J ⟶ Spec (CommRingCat.of R)}
variable (G : RelativeGroupLaw R f) (hc : G.IsCommutative)
variable (hm : ∀ n : ℕ+, IsFinite (G.schemeNsmul n) ∧ Flat (G.schemeNsmul n) ∧
  Surjective (G.schemeNsmul n))

local notation "M" => G.AlgPoints hc Ω

/-- Finiteness of multiplication suffices to give finite geometric torsion.
No invertibility of the degree is required. -/
theorem finite_torsionLevel_of_schemeNsmul (m : ℕ+) (h : IsFinite (G.schemeNsmul m)) :
    Finite (torsionLevel M m) := by
  have : IsFinite (G.schemeKerStr m) :=
    MorphismProperty.of_isPullback (P := @IsFinite)
      (G.endKer_cartesian (G.nsmul f m idPoint)) h
  apply (G.torsionLevelEquivAlgSchemeKerPoints hc Ω m).finite_iff.mpr
  exact SchemeTheory.Affine.FiniteScheme.finite_fieldPoints Ω (G.schemeKerStr m)

variable [IsAlgClosed Ω]

include hm in
/-- Geometric points of the original group are divisible at every prime. -/
theorem divisible_residuePoints (m : ℕ) (hm₀ : m ≠ 0) :
    Function.Surjective (fun x : M => m • x) := by
  obtain ⟨hfin, _, hsurj⟩ := hm ⟨m, Nat.pos_of_ne_zero hm₀⟩
  have : IsFinite (G.schemeNsmul m) := hfin
  have : Surjective (G.schemeNsmul m) := hsurj
  exact G.surjective_nsmul_algPoints_of_schemeNsmul hc Ω m

variable (k : Type u) [Field k] [Fintype k] [Algebra R k] [Algebra k Ω]
variable [IsScalarTower R k Ω] [Algebra.IsAlgebraic k Ω]
variable [LocallyOfFiniteType f] [CompactSpace J] (n : ℕ+)

local notation "D" => frobeniusDifference (residuePointFrobenius k Ω G hc) (n : ℕ)
local notation "C" => FullTateModule M ⧸ AddMonoidHom.range (FullTateModule.map D)

/-- The connecting isomorphism on the actual subgroup of points fixed by
arithmetic Frobenius to the nth power. -/
def residueConnectingEquiv : (D).ker ≃+ C := by
  have : Finite (D).ker := finite_residuePointFrobenius_ker k Ω G hc n n.ne_zero
  have (m : ℕ+) : Finite (torsionLevel M m) :=
    finite_torsionLevel_of_schemeNsmul Ω G hc m (hm m).1
  exact connectingEquiv D (divisible_residuePoints Ω G hc hm)

/-- Computing a connecting class needs just one compatible family lifting
the point, with any denominator. -/
theorem residueConnectingEquiv_apply (z : (D).ker) (m : ℕ+) (u v : FullTateModule M)
    (hu : evaluation M m u = z.val) (hv : FullTateModule.map D u = (m : ℕ) • v) :
    residueConnectingEquiv Ω G hc hm k n z = QuotientAddGroup.mk' _ v := by
  have : Finite (D).ker := finite_residuePointFrobenius_ker k Ω G hc n n.ne_zero
  have (a : ℕ+) : Finite (torsionLevel M a) :=
    finite_torsionLevel_of_schemeNsmul Ω G hc a (hm a).1
  exact connectingEquiv_apply D (divisible_residuePoints Ω G hc hm) z m u v hu hv

/-- The finite torsion quotient used for the cover exists, is surjective
and computes the same connecting class on every division point. -/
theorem exists_residueDivisionQuotient :
    ∃ (m : ℕ+) (q : torsionLevel M m →+ C), Function.Surjective q ∧
      (∀ x, q (projection M m x) = QuotientAddGroup.mk' _ x) ∧
      ∀ (z : (D).ker) (y : M), (m : ℕ) • y = z.val →
        ∀ w : torsionLevel M m, w.val = D y →
          q w = residueConnectingEquiv Ω G hc hm k n z := by
  have : Finite (D).ker := finite_residuePointFrobenius_ker k Ω G hc n n.ne_zero
  have (a : ℕ+) : Finite (torsionLevel M a) :=
    finite_torsionLevel_of_schemeNsmul Ω G hc a (hm a).1
  let h := divisible_residuePoints Ω G hc hm
  let m := kernelOrder D
  have hd : ∀ c : C, (m : ℕ) • c = 0 := kernelOrder_nsmul_cokernel D h
  exact ⟨m, torsionCokernelMap D h m hd, torsionCokernelMap_surjective D h m hd,
    torsionCokernelMap_projection D h m hd, torsionCokernelMap_division D h m hd⟩

end AnabelianGeometry.WeightFiltration

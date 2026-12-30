/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.KummerCoefficients
public import Nyll.NeukirchUchida.Positive.Rank.RankBound

/-! # Reduction of Kummer coefficients in equal positive characteristic -/

public section

noncomputable section

namespace Nyll.NeukirchUchida.Positive

open IsLocalRing KummerMap Horizontal

variable {A B : Type*} [Field A] [Field B] (p : ℕ) [Fact p.Prime]
    [IsAlgClosed A] [CharP A p] (U : ValuationSubring A) (n : ℕ) [NeZero n]

include p in
private theorem exists_residueRoots :
    ∃ e : rootsOfUnity n A ≃* rootsOfUnity n (ResidueField U),
      ∀ ζ, (e ζ).val.val = residue U (integralRoot U ζ) := by
  let _ : Algebra (ZMod p) A := ZMod.algebra _ _
  have := trivial_on_finite (ZMod p) U
  let Ω := AlgebraicClosure (ZMod p)
  let i : Ω →ₐ[ZMod p] A := IsAlgClosed.lift
  have hi (x : Ω) : i x ∈ U := by
    by_cases h : i x = 0
    · rw [h]
      exact U.zero_mem
    apply (U.valuation_le_one_iff _).mp
    by_contra! hc
    exact Valuation.transcendental_of_ne_one (ZMod p) _ h hc.ne'
      ((isAlgebraic_algHom_iff i i.injective).mpr (Algebra.IsAlgebraic.isAlgebraic x))
  let j := (residue U).comp (i.toRingHom.codRestrict U hi)
  let f := rootsFromConstants i.toRingHom n
  refine ⟨f.symm.trans (rootsFromConstants j n), fun ζ ↦ ?_⟩
  obtain ⟨x, rfl⟩ := f.surjective ζ
  rw [MulEquiv.trans_apply, MulEquiv.symm_apply_apply]
  rfl

/-- Reduction is a bijection on all groups of roots of unity. -/
def residueRoots : rootsOfUnity n A ≃* rootsOfUnity n (ResidueField U) :=
  (exists_residueRoots p U n).choose

theorem residueRoots_apply (ζ : rootsOfUnity n A) :
    (residueRoots p U n ζ).val.val = residue U (integralRoot U ζ) :=
  (exists_residueRoots p U n).choose_spec ζ

/-- Reduction on roots intertwines decomposition with the action on residues. -/
theorem residueRoots_action {K : Type*} [Field K] [Algebra K A]
    (g : U.decompositionSubgroup K) (ζ : rootsOfUnity n A) :
    residueRoots p U n (restrictRootsOfUnity g.val n ζ) =
      restrictRootsOfUnity (residueAction K U g) n (residueRoots p U n ζ) := by
  apply rootsOfUnity.coe_injective
  change (residueRoots p U n (restrictRootsOfUnity g.val n ζ)).val.val =
    residueAction K U g (residueRoots p U n ζ).val.val
  rw [residueRoots_apply, residueRoots_apply, residueAction_apply]
  rfl

variable [IsAlgClosed B] [CharP B p] (W : ValuationSubring B) {n}

/-- Transport of coefficients induced on residue fields. -/
def residueCoefficients (χ : rootsOfUnity n B ≃* rootsOfUnity n A) :
    rootsOfUnity n (ResidueField W) ≃* rootsOfUnity n (ResidueField U) :=
  ((residueRoots p W n).symm.trans χ).trans (residueRoots p U n)

theorem residueCoefficients_apply (χ : rootsOfUnity n B ≃* rootsOfUnity n A)
    (ζ : rootsOfUnity n B) :
    residueCoefficients p U W χ (residueRoots p W n ζ) = residueRoots p U n (χ ζ) := by
  rw [residueCoefficients, MulEquiv.trans_apply, MulEquiv.trans_apply,
    MulEquiv.symm_apply_apply]

private theorem residueRoots_incl {m : ℕ} [NeZero m] (d : m ∣ n) (ζ : rootsOfUnity m A) :
    incl d (residueRoots p U m ζ) = residueRoots p U n (incl d ζ) := by
  apply rootsOfUnity.coe_injective
  change (residueRoots p U m ζ).val.val = (residueRoots p U n (incl d ζ)).val.val
  rw [residueRoots_apply, residueRoots_apply]
  rfl

/-- Reducing coefficients and restricting the exponent commute. -/
theorem cut_residueCoefficients {m : ℕ} [NeZero m] (d : m ∣ n)
    (χ : rootsOfUnity n B ≃* rootsOfUnity n A) :
    cut d (residueCoefficients p U W χ) = residueCoefficients p U W (cut d χ) := by
  apply MulEquiv.ext
  intro ζ
  obtain ⟨x, rfl⟩ := (residueRoots p W m).surjective ζ
  rw [residueCoefficients_apply]
  apply rootsOfUnity.coe_injective
  change (residueCoefficients p U W χ (incl d (residueRoots p W m x))).val.val =
    (residueRoots p U m (cut d χ x)).val.val
  rw [residueRoots_incl, residueCoefficients_apply, residueRoots_apply, residueRoots_apply]
  rfl

end Nyll.NeukirchUchida.Positive

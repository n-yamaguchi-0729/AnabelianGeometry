/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.AlgebraicCurves.FunctionFields.Extensions.InvariantSubfield
public import Nyll.SchemeTheory.FunctionFields.InvariantAffineModel
public import Nyll.AlgebraicCurves.FiniteFields.InvariantPrimeDivisor
import Nyll.SchemeTheory.FunctionFields.RelativelyClosedFractionFields
import StacksFrontier.RingTheory.KrullDimension.FiniteTypeOverField

/-! # Affine models with an invariant divisor -/

public section

universe u

open IntermediateField

namespace AlgebraicCurve

variable {k E : Type u} [Field k] [Finite k] [Field E] [Algebra k E]
    [Algebra.EssFiniteType k E]

/-- A periodic automorphism on a function field of positive transcendence degree
preserves a prime divisor on a normal affine model. The model may be required
to contain a prescribed finite set of rational functions. -/
theorem exists_invariant_affine_divisor (g : Gal(E/k))
    {n : ℕ} (hn : 0 < n) (hg : g ^ n = 1) (hd : Algebra.trdeg k E ≠ 0)
    (s : Set E) (hs : s.Finite) :
    ∃ C : Subalgebra k E, Algebra.FiniteType k C ∧ IsFractionRing C E ∧
      IsIntegrallyClosed C ∧ s ⊆ C ∧ ∃ τ : C ≃ₐ[k] C, (∀ x : C, (τ x : E) = g x) ∧
        ∃ P : Ideal C, P.IsPrime ∧ P.height = 1 ∧ ∀ x, τ x ∈ P ↔ x ∈ P := by
  obtain ⟨F, hF, hdeg, hf, f, hf', hfix⟩ := exists_invariant_curve_subfield g hn hg hd
  obtain ⟨R, hR, hfrac, hint, -, σ, hσ, hres⟩ :=
    FieldTheory.exists_invariant_affine_model f hn hf' ∅ Set.finite_empty
  have hdim : ringKrullDim R = 1 := by
    rw [(ringKrullDim_eq_trdeg_and_ringKrullDim_localization_eq_trdeg.{u, u, u, u}
      k R F).1, hdeg, map_one, WithBot.coe_one]
  let a := F.val.comp R.val
  obtain ⟨t, ht⟩ := Algebra.FiniteType.out (R := k) (A := R)
  obtain ⟨C, hC, he, hc, hsub, τ, -, hτ⟩ :=
    FieldTheory.exists_invariant_affine_model g hn hg (s ∪ a '' (t : Set R))
      (hs.union (t.finite_toSet.image a))
  have hle : Algebra.adjoin k (t : Set R) ≤ C.comap a :=
    Algebra.adjoin_le fun r hr ↦ hsub (Or.inr (Set.mem_image_of_mem a hr))
  rw [ht] at hle
  let i : R →ₐ[k] C := a.codRestrict C fun r ↦
    hle (show r ∈ (⊤ : Subalgebra k R) from trivial)
  let _ : Algebra R C := i.toRingHom.toAlgebra
  have : IsScalarTower k R C := IsScalarTower.of_algebraMap_eq fun r ↦ (i.commutes r).symm
  have : FaithfulSMul R C := (faithfulSMul_iff_algebraMap_injective R C).mpr
    fun _ _ eq ↦ Subtype.ext (Subtype.ext (congrArg (fun c : C ↦ (c : E)) eq))
  have htau (r : R) : τ (algebraMap R C r) = algebraMap R C (σ r) := by
    refine Subtype.ext ((hτ (i r)).trans ?_)
    exact ((congrArg F.val (hres r)).trans (hfix r)).symm
  have hgi (x : E) (hx : IsAlgebraic F x) : x ∈ Set.range (algebraMap F E) :=
    ⟨⟨x, hf x hx⟩, rfl⟩
  obtain ⟨P, hp, hh, -, hi⟩ := exists_invariant_prime_divisor hdim σ hn hσ τ htau
    (fun x hx ↦ IsFractionRing.mem_adjoin_range_of_isAlgebraic (F := F) (E := E) k R C
      (fun _ ↦ rfl) hgi x hx.isIntegral.isAlgebraic) (one_ne_zero (α := C))
  exact ⟨C, hC, he, hc, Set.subset_union_left.trans hsub, τ, hτ, P, hp, hh, hi⟩

end AlgebraicCurve

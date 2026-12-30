/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.GaloisCohomology.FieldTheory.FiniteAlgebraicConstants
public import Nyll.AlgebraicCurves.FunctionFields.Transcendence.IsAlgebraicAdjoinTranscendental
public import Mathlib.FieldTheory.Galois.Basic
import Mathlib.Data.ZMod.QuotientGroup

/-! # Invariant function fields of curves -/

public section

universe u v

open IntermediateField

namespace AlgebraicCurve

variable {k : Type u} {E : Type v} [Field k] [Field E] [Algebra k E]

private theorem simple_degree {x : E} (hx : Transcendental k x) :
    Algebra.trdeg k k⟮x⟯ = 1 := by
  let y : k⟮x⟯ := ⟨x, mem_adjoin_simple_self _ _⟩
  have hy : Transcendental k y := fun h ↦ hx (h.algHom k⟮x⟯.val)
  have h : adjoin k ({y} : Set k⟮x⟯) = ⊤ := by
    apply IntermediateField.map_injective k⟮x⟯.val
    rw [adjoin_map, Set.image_singleton, IntermediateField.map_top, fieldRange_val]
    rfl
  have : Algebra.IsAlgebraic (adjoin k ({y} : Set k⟮x⟯)) k⟮x⟯ := by
    rw [h]
    infer_instance
  exact trdeg_eq_one_of_transcendental_of_isAlgebraic_adjoin hy

private theorem fixed_transcendental (g : Gal(E/k)) {n : ℕ}
    (hn : 0 < n) (hg : g ^ n = 1) (hd : Algebra.trdeg k E ≠ 0) :
    ∃ x : E, Transcendental k x ∧ ∀ z : k⟮x⟯, g z = z := by
  let H := Subgroup.zpowers g
  have : Finite H := (isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, hg⟩).finite_zpowers
  let F := fixedField H
  have : FiniteDimensional F E := inferInstanceAs (FiniteDimensional (FixedPoints.subfield H E) E)
  obtain ⟨a, ha⟩ : ∃ a : F, Transcendental k a := by
    by_contra! h
    have : Algebra.IsAlgebraic k F := ⟨h⟩
    have : Algebra.IsAlgebraic k E := Algebra.IsAlgebraic.trans k F E
    exact hd trdeg_eq_zero
  have hx : Transcendental k (a : E) :=
    (transcendental_algebraMap_iff (algebraMap F E).injective).mpr ha
  have he : k⟮(a : E)⟯ ≤ F := adjoin_simple_le_iff.mpr a.property
  exact ⟨a, hx, fun z ↦ (mem_fixedField_iff H _).mp (he z.property) g (Subgroup.mem_zpowers g)⟩

/-- A periodic automorphism preserves a relatively algebraically closed
one-variable function field. The action on this subfield is allowed to
have a nontrivial kernel. -/
theorem exists_invariant_curve_subfield [Algebra.EssFiniteType k E] (g : Gal(E/k))
    {n : ℕ} (hn : 0 < n) (hg : g ^ n = 1) (hd : Algebra.trdeg k E ≠ 0) :
    ∃ F : IntermediateField k E, Algebra.EssFiniteType k F ∧ Algebra.trdeg k F = 1 ∧
      (∀ x : E, IsAlgebraic F x → x ∈ F) ∧
      ∃ σ : Gal(F/k), σ ^ n = 1 ∧ ∀ x : F, (σ x : E) = g x := by
  obtain ⟨t, ht, hf⟩ := fixed_transcendental g hn hg hd
  let T := k⟮t⟯
  let F := algebraicClosure T E
  have : Algebra.EssFiniteType T E := Algebra.EssFiniteType.of_comp k T E
  have : Module.Finite T F := FieldTheory.finite_algebraic_subextension T F E
  have hfg : Algebra.EssFiniteType k F := Algebra.EssFiniteType.comp k T F
  have : FaithfulSMul T F := (faithfulSMul_iff_algebraMap_injective T F).mpr
    (algebraMap T F).injective
  have he : Algebra.trdeg k F = 1 := by
    rw [← trdeg_add_eq k T, trdeg_eq_zero (R := T), add_zero]
    exact simple_degree ht
  let s : Gal(E/T) := AlgEquiv.ofCommutes g.toRingEquiv hf
  let σ : Gal(F/k) := s.algebraicClosure.restrictScalars k
  have hp (x : F) (m : ℕ) : ((σ ^ m) x : E) = (g ^ m) x := by
    induction m with
    | zero => rw [pow_zero, pow_zero]; rfl
    | succ m ih =>
      rw [pow_succ', pow_succ', AlgEquiv.mul_apply, AlgEquiv.mul_apply, ← ih]
      rfl
  have hs : σ ^ n = 1 := by
    refine AlgEquiv.ext fun x ↦ Subtype.ext ?_
    rw [hp, hg]
    rfl
  refine ⟨F.restrictScalars k, hfg, he, ?_, σ, hs, fun _ ↦ rfl⟩
  · intro x hx
    exact mem_algebraicClosure_iff.mpr (isIntegral_trans x
      (show IsIntegral F x from hx.isIntegral)).isAlgebraic

end AlgebraicCurve

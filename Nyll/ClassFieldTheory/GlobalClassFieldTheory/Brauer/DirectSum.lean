/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.DirectSum.Basic
public import Mathlib.Data.Finset.Sum
public import Nyll.ClassFieldTheory.GlobalClassFieldTheory.Brauer.FiniteLocalizedStage

/-! # Brauer localization into the direct sum over all places -/

public section

noncomputable section

open IsDedekindDomain NumberField
open scoped DirectSum NumberField

namespace ClassFieldTheory.Brauer

universe u

variable (K : Type u) [Field K] [NumberField K]

/-- The finite and infinite places with their original completions. -/
abbrev Place := HeightOneSpectrum (𝓞 K) ⊕ InfinitePlace K

/-- The original completion at a finite or infinite place. -/
abbrev placeCompletion : Place K → Type u
  | Sum.inl v => v.adicCompletion K
  | Sum.inr v => v.Completion

instance placeCompletionField : (v : Place K) → Field (placeCompletion K v)
  | Sum.inl v => inferInstanceAs (Field (v.adicCompletion K))
  | Sum.inr v => inferInstanceAs (Field v.Completion)

/-- The restriction on continuous Brauer groups of the indicated completion. -/
@[expose]
def placeRestriction : (v : Place K) → Br K →+ Br (placeCompletion K v)
  | Sum.inl v => finitePlaceRestriction K v
  | Sum.inr v => infinitePlaceRestriction K v

private theorem exists_placeRestriction_support (x : Br K) :
    ∃ S : Finset (Place K), ∀ v : Place K, v ∉ S → placeRestriction K v x = 0 := by
  classical
  obtain ⟨S, hS⟩ := finitePlaceRestriction_hasFiniteSupport x
  refine ⟨S.disjSum Finset.univ, ?_⟩
  intro v hv
  cases v with
  | inl v => exact hS v (fun hin => hv (Finset.inl_mem_disjSum.mpr hin))
  | inr v => exact (hv (Finset.inr_mem_disjSum.mpr (Finset.mem_univ _))).elim

private def directSumOfSupport {ι : Type*} {M : ι → Type*} [∀ i, AddCommMonoid (M i)]
    (f : ∀ i, M i) (hf : ∃ s : Finset ι, ∀ i, i ∉ s → f i = 0) : ⨁ i, M i :=
  DFinsupp.mk' f (Trunc.mk ⟨hf.choose.val, fun i =>
    (Classical.em (i ∈ hf.choose)).imp_right (hf.choose_spec i)⟩)

private def localizedTuple (x : Br K) : ⨁ v : Place K, Br (placeCompletion K v) :=
  directSumOfSupport (M := fun v : Place K => Br (placeCompletion K v))
    (fun v => placeRestriction K v x) (exists_placeRestriction_support K x)

private theorem localizedTuple_apply (x : Br K) (v : Place K) :
    localizedTuple K x v = placeRestriction K v x := rfl

/-- The global Brauer localization map into the actual direct sum of local groups. -/
def localization : Br K →+ (⨁ v : Place K, Br (placeCompletion K v)) where
  toFun := localizedTuple K
  map_zero' := DFinsupp.ext fun v => map_zero (placeRestriction K v)
  map_add' x y := DFinsupp.ext fun v => map_add (placeRestriction K v) x y

/-- Each direct-sum coordinate is the original restriction at that place. -/
@[simp]
theorem localization_apply (x : Br K) (v : Place K) :
    localization K x v = placeRestriction K v x :=
  localizedTuple_apply K x v

/-- The direct sum of the finite local groups and the product of the infinite local groups. -/
abbrev FiniteInfiniteLocalBrauer :=
  (⨁ v : HeightOneSpectrum (𝓞 K), Br (v.adicCompletion K)) ×
    ((v : InfinitePlace K) → Br v.Completion)

private def splitFiniteRight {ι κ : Type*} [Fintype κ] (M : ι ⊕ κ → Type*)
    [∀ i, AddCommMonoid (M i)] :
    (⨁ i, M i) ≃+ (⨁ i, M (Sum.inl i)) × (∀ j, M (Sum.inr j)) where
  toFun x := ⟨DFinsupp.comapDomain Sum.inl Sum.inl_injective x, fun j => x (Sum.inr j)⟩
  invFun x := directSumOfSupport (M := M) (Sum.rec (fun i => x.1 i) x.2) (by
    classical
    refine ⟨x.1.support.disjSum Finset.univ, ?_⟩
    rintro (i | j) h
    · exact DFinsupp.notMem_support_iff.mp fun hi => h (Finset.inl_mem_disjSum.mpr hi)
    · exact (h (Finset.inr_mem_disjSum.mpr (Finset.mem_univ j))).elim)
  left_inv x := DirectSum.ext fun i => by cases i <;> rfl
  right_inv x := Prod.ext (DirectSum.ext fun _ => rfl) rfl
  map_add' x y :=
    Prod.ext (DFinsupp.comapDomain_add Sum.inl Sum.inl_injective x y) (funext fun _ => rfl)

/-- The finite/infinite product gives the same all-place family with the original coordinates. -/
def finiteInfiniteLocalBrauerEquiv :
    (⨁ w : Place K, Br (placeCompletion K w)) ≃+ FiniteInfiniteLocalBrauer K :=
  splitFiniteRight (fun w : Place K => Br (placeCompletion K w))

end ClassFieldTheory.Brauer

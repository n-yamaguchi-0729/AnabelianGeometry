/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.AnabelianGeometry.ProjectiveLine.GaloisDescent
import Mathlib.Tactic.FinCases

/-!
# Ordered rational configurations on a projective line

The first three labels of a configuration give a projective frame. We take
the quotient by actual linear changes of homogeneous coordinates. The cross
ratios of the remaining labels identify this quotient with an ordered
configuration in the affine line minus zero and one.

This is a calculation over a field. It does not assume representability of
the moduli problem for families of pointed curves.
-/

@[expose] public section

noncomputable section

namespace Nyll.ModuliOfCurves.GenusZero

open AnabelianGeometry.ProjectiveLine

universe u v

/-- The three reference labels, followed by the labels in `ι`. -/
abbrev Marking (K : Type u) [Field K] (ι : Type v) :=
  (Fin 3 ⊕ ι) ↪ Projectivization K (K × K)

/-- Finite coordinates distinct from the two remaining reference points. -/
abbrev Parameters (K : Type u) [Field K] (ι : Type v) :=
  ι ↪ {t : K // t ≠ 0 ∧ t ≠ 1}

variable {K : Type u} [Field K] {ι : Type v}

/-- The order here agrees with the cross ratio convention used by NYLL. -/
def frame (K : Type u) [Field K] : Fin 3 ↪ Projectivization K (K × K) where
  toFun := ![affinePoint 0, infinityPoint, affinePoint 1]
  inj' := by
    have h₀ : affinePoint (0 : K) ≠ infinityPoint := affinePoint_ne_infinityPoint _
    have h₁ : affinePoint (1 : K) ≠ infinityPoint := affinePoint_ne_infinityPoint _
    have h : affinePoint (0 : K) ≠ affinePoint 1 := affinePoint_injective.ne zero_ne_one
    intro i j hij
    fin_cases i <;> fin_cases j
    · rfl
    · exact (h₀ hij).elim
    · exact (h hij).elim
    · exact (h₀ hij.symm).elim
    · rfl
    · exact (h₁ hij.symm).elim
    · exact (h hij.symm).elim
    · exact (h₁ hij).elim
    · rfl

/-- Adjoin the fixed frame to an ordered configuration of admissible parameters. -/
def standard (z : Parameters K ι) : Marking K ι where
  toFun := Sum.elim (frame K) fun i => affinePoint (z i).val
  inj' := by
    refine (frame K).injective.sumElim
      (affinePoint_injective.comp (Subtype.val_injective.comp z.injective)) ?_
    intro i j h
    fin_cases i
    · exact (z j).property.1 (affinePoint_injective h.symm)
    · exact affinePoint_ne_infinityPoint _ h.symm
    · exact (z j).property.2 (affinePoint_injective h.symm)

theorem standard_frame (z : Parameters K ι) (i : Fin 3) :
    standard z (.inl i) = frame K i := rfl

theorem standard_extra (z : Parameters K ι) (i : ι) :
    standard z (.inr i) = affinePoint (z i).val := rfl

section Coordinates

variable (x : Marking K ι)

theorem ref_ne {i j : Fin 3} (h : i ≠ j) : x (.inl i) ≠ x (.inl j) :=
  x.injective.ne fun he => h (Sum.inl.inj he)

theorem extra_ne (i : ι) (j : Fin 3) : x (.inr i) ≠ x (.inl j) :=
  x.injective.ne (by intro h; cases h)

/-- Coordinate change sending the reference labels to zero, infinity and one. -/
def normalizer : Projectivization K (K × K) ≃ Projectivization K (K × K) :=
  normalizeTriple (x (.inl 0)) (x (.inl 1)) (x (.inl 2))
    (ref_ne x (by decide)) (ref_ne x (by decide)) (ref_ne x (by decide))

theorem normalizer_frame (j : Fin 3) : normalizer x (x (.inl j)) = frame K j := by
  fin_cases j
  · exact normalizeTriple_first _ _ _ _ _ _
  · exact normalizeTriple_second _ _ _ _ _ _
  · exact normalizeTriple_third _ _ _ _ _ _

theorem normalizer_extra (i : ι) :
    normalizer x (x (.inr i)) =
      affinePoint (crossRatio (x (.inl 0)) (x (.inl 1)) (x (.inl 2)) (x (.inr i))) :=
  normalizeTriple_apply _ _ _ _ _ _ _ (extra_ne x i 1)

/-- The normalized parameters vary injectively in the extra labels. -/
def parameters : Parameters K ι where
  toFun i := ⟨crossRatio (x (.inl 0)) (x (.inl 1)) (x (.inl 2)) (x (.inr i)), by
    constructor
    · intro h
      apply extra_ne x i 0
      apply (normalizer x).injective
      rw [normalizer_extra, h, normalizer_frame]
      rfl
    · intro h
      apply extra_ne x i 2
      apply (normalizer x).injective
      rw [normalizer_extra, h, normalizer_frame]
      rfl⟩
  inj' := by
    intro i j h
    apply Sum.inr.inj (α := Fin 3)
    apply x.injective
    apply (normalizer x).injective
    rw [normalizer_extra, normalizer_extra]
    exact congrArg affinePoint (congrArg Subtype.val h)

theorem parameters_apply (i : ι) :
    (parameters x i).val =
      crossRatio (x (.inl 0)) (x (.inl 1)) (x (.inl 2)) (x (.inr i)) := rfl

theorem normalizer_apply (i : Fin 3 ⊕ ι) :
    normalizer x (x i) = standard (parameters x) i := by
  cases i with
  | inl j => exact normalizer_frame x j
  | inr j => exact normalizer_extra x j

end Coordinates

theorem parameters_standard (z : Parameters K ι) : parameters (standard z) = z := by
  apply Function.Embedding.ext
  intro i
  apply Subtype.ext
  change crossRatio (affinePoint (0 : K)) infinityPoint (affinePoint 1)
    (affinePoint (z i).val) = (z i).val
  unfold affinePoint infinityPoint
  rw [crossRatio_mk]
  exact homogeneousCrossRatio_zero_infty_one _

/-- The orbit relation only uses a single invertible linear map for all labels. -/
def ProjectivelyEquivalent (x y : Marking K ι) : Prop :=
  ∃ f : (K × K) ≃ₗ[K] (K × K), ∀ i, projectiveLinearEquiv f (x i) = y i

/-- The cross ratios are complete invariants of the ordered orbit. -/
theorem projectivelyEquivalent_iff (x y : Marking K ι) :
    ProjectivelyEquivalent x y ↔ parameters x = parameters y := by
  constructor
  · rintro ⟨f, hf⟩
    apply Function.Embedding.ext
    intro i
    apply Subtype.ext
    rw [parameters_apply, parameters_apply, ← hf, ← hf, ← hf, ← hf,
      crossRatio_projectiveLinearEquiv]
  · intro h
    refine ⟨matchTriplesLinearEquiv (x (.inl 0)) (x (.inl 1)) (x (.inl 2))
      (y (.inl 0)) (y (.inl 1)) (y (.inl 2))
      (ref_ne x (by decide)) (ref_ne x (by decide)) (ref_ne x (by decide))
      (ref_ne y (by decide)) (ref_ne y (by decide)) (ref_ne y (by decide)), ?_⟩
    intro i
    rw [projectiveLinearEquiv_matchTriplesLinearEquiv]
    apply (normalizer y).injective
    change normalizer y ((normalizer y).symm (normalizer x (x i))) = _
    rw [Equiv.apply_symm_apply, normalizer_apply, normalizer_apply, h]

/-- Uniqueness concerns the projective transformation. A linear representative
is still only determined up to a nonzero scalar. -/
theorem existsUnique_projectivity {x y : Marking K ι} (h : parameters x = parameters y) :
    ∃! e : Projectivization K (K × K) ≃ Projectivization K (K × K),
      (∃ f : (K × K) ≃ₗ[K] (K × K), e = projectiveLinearEquiv f) ∧ ∀ i, e (x i) = y i := by
  obtain ⟨f, hf⟩ := (projectivelyEquivalent_iff x y).mpr h
  refine ⟨projectiveLinearEquiv f, ⟨⟨f, rfl⟩, hf⟩, ?_⟩
  rintro _ ⟨⟨g, rfl⟩, hg⟩
  exact projectiveLinearEquiv_eq_of_three g f (x (.inl 0)) (x (.inl 1)) (x (.inl 2))
    (ref_ne x (by decide)) (ref_ne x (by decide)) (ref_ne x (by decide))
    ((hg _).trans (hf _).symm) ((hg _).trans (hf _).symm) ((hg _).trans (hf _).symm)

variable (K ι)

/-- Ordered rational configurations modulo projective transformations. -/
def projectiveSetoid : Setoid (Marking K ι) where
  r := ProjectivelyEquivalent
  iseqv := by
    constructor
    · intro x
      exact (projectivelyEquivalent_iff x x).mpr rfl
    · intro x y h
      exact (projectivelyEquivalent_iff y x).mpr ((projectivelyEquivalent_iff x y).mp h).symm
    · intro x y z h k
      exact (projectivelyEquivalent_iff x z).mpr
        (((projectivelyEquivalent_iff x y).mp h).trans ((projectivelyEquivalent_iff y z).mp k))

/-- Rigidification by the first three labels, with an explicit inverse. -/
def classification : Quotient (projectiveSetoid K ι) ≃ Parameters K ι where
  toFun := Quotient.lift parameters (fun x y => (projectivelyEquivalent_iff x y).mp)
  invFun := fun z => Quotient.mk _ (standard z)
  left_inv := by
    intro q
    refine Quotient.inductionOn q fun x => Quotient.sound ?_
    exact (projectivelyEquivalent_iff _ x).mpr (parameters_standard (parameters x))
  right_inv := parameters_standard

end Nyll.ModuliOfCurves.GenusZero

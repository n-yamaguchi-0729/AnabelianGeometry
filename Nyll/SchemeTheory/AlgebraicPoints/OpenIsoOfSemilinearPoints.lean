/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.AlgClosed.Basic
public import Mathlib.AlgebraicGeometry.OpenImmersion

/-! # Restricting a semilinear isomorphism along open immersions using rational points -/

public section

noncomputable section

open CategoryTheory

namespace AlgebraicGeometry.Scheme

universe u

variable {L : Type u} [Field L] [IsAlgClosed L]

private theorem range_subset_of_sections
    {Y Z C : Scheme.{u}} (q : Y ⟶ Spec (.of L)) [LocallyOfFiniteType q]
    (j : Y ⟶ C) (i : Z ⟶ C) [IsOpenImmersion i]
    (h : ∀ P : {p : Spec (.of L) ⟶ Y // p ≫ q = 𝟙 _},
      j (P.val (IsLocalRing.closedPoint L)) ∈ Set.range i) :
    Set.range j ⊆ Set.range i := by
  rintro _ ⟨x, rfl⟩
  by_contra hx
  have : JacobsonSpace Y := LocallyOfFiniteType.jacobsonSpace q
  have hu : IsOpen (j ⁻¹' Set.range i) := (IsOpenImmersion.isOpen_range i).preimage j.continuous
  obtain ⟨z, hz, hc⟩ := nonempty_inter_closedPoints (Z := (j ⁻¹' Set.range i)ᶜ)
    ⟨x, hx⟩ hu.isClosed_compl.isLocallyClosed
  change IsClosed ({z} : Set Y) at hc
  have hmem := h ⟨pointOfClosedPoint q z hc, pointOfClosedPoint_comp q z hc⟩
  have he := pointOfClosedPoint_apply q z hc (IsLocalRing.closedPoint L)
  exact hz ((congrArg (fun y : Y => j y ∈ Set.range i) he).mp hmem)

/-- For locally finite type schemes over algebraically closed constants, the
semilinear action on all rational points identifies the two open subschemes.
The restricted isomorphism realizes the original bijection with the same twist. -/
theorem exists_openIso_of_semilinear_points
    {Y₁ Y₂ C₁ C₂ : Scheme.{u}}
    (q₁ : Y₁ ⟶ Spec (.of L)) (q₂ : Y₂ ⟶ Spec (.of L))
    [LocallyOfFiniteType q₁] [LocallyOfFiniteType q₂]
    (c₁ : C₁ ⟶ Spec (.of L)) (c₂ : C₂ ⟶ Spec (.of L))
    (i₁ : Y₁ ⟶ C₁) (i₂ : Y₂ ⟶ C₂) [IsOpenImmersion i₁] [IsOpenImmersion i₂]
    (hi₁ : i₁ ≫ c₁ = q₁) (hi₂ : i₂ ≫ c₂ = q₂)
    (w : {p : Spec (.of L) ⟶ Y₁ // p ≫ q₁ = 𝟙 _} ≃
      {p : Spec (.of L) ⟶ Y₂ // p ≫ q₂ = 𝟙 _})
    (s : Spec (.of L) ⟶ Spec (.of L)) (t : C₁ ≅ C₂)
    (ht : t.hom ≫ c₂ ≫ s = c₁)
    (hw : ∀ P : {p : Spec (.of L) ⟶ Y₁ // p ≫ q₁ = 𝟙 _},
      s ≫ P.val ≫ i₁ ≫ t.hom = (w P).val ≫ i₂) :
    ∃ f : Y₁ ≅ Y₂, (f.hom ≫ q₂ ≫ s = q₁) ∧
      ∀ P : {p : Spec (.of L) ⟶ Y₁ // p ≫ q₁ = 𝟙 _},
        s ≫ P.val ≫ f.hom = (w P).val := by
  let a := IsLocalRing.closedPoint L
  have he (P : {p : Spec (.of L) ⟶ Y₁ // p ≫ q₁ = 𝟙 _}) :
      (i₁ ≫ t.hom) (P.val a) = i₂ ((w P).val a) := by
    have h := congrArg (fun f : Spec (.of L) ⟶ C₂ => f a) (hw P)
    change (i₁ ≫ t.hom) (P.val (s a)) = i₂ ((w P).val a) at h
    rw [Subsingleton.elim (s a) a] at h
    exact h
  have hr : Set.range (i₁ ≫ t.hom) = Set.range i₂ := by
    apply Set.Subset.antisymm
    · apply range_subset_of_sections q₁
      intro P
      exact ⟨(w P).val a, (he P).symm⟩
    · apply range_subset_of_sections q₂
      intro Q
      obtain ⟨P, rfl⟩ := w.surjective Q
      exact ⟨P.val a, he P⟩
  let f := IsOpenImmersion.isoOfRangeEq (i₁ ≫ t.hom) i₂ hr
  have hf : f.hom ≫ i₂ = i₁ ≫ t.hom := IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _
  refine ⟨f, ?_, ?_⟩
  · rw [← hi₂, Category.assoc, ← Category.assoc f.hom, hf, Category.assoc, ht, hi₁]
  · intro P
    apply (cancel_mono i₂).mp
    rw [Category.assoc, Category.assoc, hf]
    exact hw P

end AlgebraicGeometry.Scheme

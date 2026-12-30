/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.FieldTheory.SeparableDegree
public import Nyll.SchemeTheory.Morphisms.MarkedIsomorphismAt

/-! # Images of a marked point in a finite set of isomorphisms -/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace AlgebraicGeometry.MarkedIsomorphismAt

universe u

/-- A finite set of geometric isomorphisms gives only finitely many images
of a specified point on the source. -/
theorem finite_targets
    {B C D S : Scheme.{u}} (c : C ⟶ B) (d : D ⟶ B)
    (s : S ⟶ B) (x : S ⟶ C) (hx : x ≫ c = s)
    [Finite {F : pullback s c ≅ pullback s d // F.hom ≫ pullback.fst s d = pullback.fst s c}] :
    Set.Finite {y : S ⟶ D | MarkedIsomorphismAt c d s x y} := by
  let t := pullback.lift (𝟙 S) x ((Category.id_comp s).trans hx.symm)
  let P := {F : pullback s c ≅ pullback s d // F.hom ≫ pullback.fst s d = pullback.fst s c}
  let g (F : P) := t ≫ F.val.hom ≫ pullback.snd s d
  apply (Set.finite_range g).subset
  intro y hy
  obtain ⟨F, hF, hpoint⟩ := exists_iso hy t (pullback.lift_fst ..) (pullback.lift_snd ..)
  exact ⟨⟨F, hF⟩, hpoint⟩

private theorem exists_extension
    {K L Ω : Type u} [Field K] [Field L] [Field Ω] [IsAlgClosed Ω]
    [Algebra K L] [Algebra.IsAlgebraic K L] (σ : K →+* Ω) :
    ∃ τ : L →+* Ω, τ.comp (algebraMap K L) = σ := by
  let : Algebra K Ω := σ.toAlgebra
  let f : L →ₐ[K] Ω := IsAlgClosed.lift
  exact ⟨f.toRingHom, RingHom.ext f.commutes⟩

private theorem exists_spec_extension
    {E K : Type u} [Field E] [Field K] [Algebra E K] (σ : Field.Emb E K) :
    ∃ θ : Spec (.of (AlgebraicClosure K)) ⟶ Spec (.of (AlgebraicClosure K)),
      θ ≫ Spec.algebraMap K (AlgebraicClosure K) = Spec.map (CommRingCat.ofHom σ.toRingHom) ∧
      θ ≫ Spec.algebraMap E (AlgebraicClosure K) = Spec.algebraMap E (AlgebraicClosure K) := by
  let Ω := AlgebraicClosure K
  obtain ⟨τ, hτ⟩ := exists_extension (L := Ω) σ.toRingHom
  have hE : τ.comp (algebraMap E Ω) = algebraMap E Ω := by
    rw [IsScalarTower.algebraMap_eq E K Ω, ← RingHom.comp_assoc, hτ,
      ← IsScalarTower.algebraMap_eq]
    exact RingHom.ext σ.commutes
  refine ⟨Spec.map (CommRingCat.ofHom τ), ?_, ?_⟩
  · rw [Spec.algebraMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp, hτ]
  · rw [Spec.algebraMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp, hE]

/-- A transcendental point of the target cannot be the image of a rational
source point when the geometric isomorphism set is finite. -/
theorem not_of_transcendental_target
    (E K : Type u) [Field E] [Field K] [Algebra E K] [Algebra.Transcendental E K]
    {C D : Scheme.{u}} (c : C ⟶ Spec (.of E)) (d : D ⟶ Spec (.of E))
    (m : Spec (.of E) ⟶ C) (hm : m ≫ c = 𝟙 _)
    (y : Spec (.of K) ⟶ D) [Mono y] :
    let s := Spec.algebraMap E (AlgebraicClosure K)
    let a := Spec.algebraMap K (AlgebraicClosure K)
    Finite {F : pullback s c ≅ pullback s d // F.hom ≫ pullback.fst s d = pullback.fst s c} →
      ¬ MarkedIsomorphismAt c d s (s ≫ m) (a ≫ y) := by
  intro s a hfin h
  have hfinite := finite_targets c d s (s ≫ m) (by rw [Category.assoc, hm, Category.comp_id])
  let g (σ : Field.Emb E K) := Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ y
  have hinj : Function.Injective g := by
    intro σ τ hστ
    have he := Spec.map_injective ((cancel_mono y).mp hστ)
    have hh : σ.toRingHom = τ.toRingHom := congrArg CommRingCat.Hom.hom he
    exact AlgHom.ext fun z => DFunLike.congr_fun hh z
  apply Set.infinite_range_of_injective hinj
  apply hfinite.subset
  rintro _ ⟨σ, rfl⟩
  obtain ⟨θ, hθ, hs⟩ := exists_spec_extension σ
  change θ ≫ s = s at hs
  change θ ≫ a = _ at hθ
  have h' := h.comp θ
  rw [← Category.assoc θ s, ← Category.assoc θ a, hs, hθ] at h'
  exact h'

end AlgebraicGeometry.MarkedIsomorphismAt

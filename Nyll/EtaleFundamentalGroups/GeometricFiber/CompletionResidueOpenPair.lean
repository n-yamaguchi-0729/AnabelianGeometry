/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.GeometricFiber.CompletionGeometricResidueFiber
public import Nyll.SchemeTheory.BaseChange.SchemeHomOver
public import Mathlib.AlgebraicGeometry.Morphisms.OpenImmersion

/-! # The literal open and proper residue fibres across completion -/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsLocalRing NeronModelInfra

namespace EtaleFundamentalGroups

universe u

private theorem isOpenImmersion_fibreRestrictAlong
    {S T X U : Scheme.{u}} (a : T ⟶ S) (f : X ⟶ S) (g : U ⟶ S)
    (j : SchemeHomOver g f) [IsOpenImmersion j.val] :
    IsOpenImmersion (fibreRestrictAlong a f g j).val := by
  let m := (fibreRestrictAlong a f g j).val
  have h₁ : m ≫ pullback.fst f a = pullback.fst g a ≫ j.val :=
    fibreRestrictAlong_coe_comp_fst a f g j
  have h₂ : m ≫ pullback.snd f a = pullback.snd g a :=
    fibreRestrictAlong_coe_comp_snd a f g j
  have ho : IsPullback (m ≫ pullback.snd f a) (pullback.fst g a) a (j.val ≫ f) := by
    rw [h₂, j.property]
    exact (IsPullback.of_hasPullback g a).flip
  have hm := IsPullback.of_right ho h₁ (IsPullback.of_hasPullback f a).flip
  exact MorphismProperty.of_isPullback (P := @IsOpenImmersion) hm.flip inferInstance

/-- The residue identification after completion carries the actual open
immersion to the original open immersion. The proper isomorphism retains the
family and residue projections. -/
theorem exists_geometricResiduePairIso_of_completionResidueSquare
    {R O k : Type u} [CommRing R] [CommRing O] [IsLocalRing O] [Field k]
    (i : R →+* O) (φ : R →+* k) (e : ResidueField O ≃+* k)
    (h : e.toRingHom.comp ((residue O).comp i) = φ)
    {X U : Scheme.{u}} (f : X ⟶ Spec (.of R)) (j : U ⟶ X) [IsOpenImmersion j] :
    let a := Spec.map (CommRingCat.ofHom i)
    let s₀ := Spec.map (CommRingCat.ofHom φ)
    let s := Spec.map (CommRingCat.ofHom (residue O))
    let β := Spec.map (CommRingCat.ofHom e.symm.toRingHom)
    let g := j ≫ f
    let f' := pullback.snd f a
    let g' := pullback.snd g a
    let jR : SchemeHomOver g f := ⟨j, rfl⟩
    let jO := fibreRestrictAlong a f g jR
    let j₀ := fibreRestrictAlong s₀ f g jR
    let j₁ := fibreRestrictAlong s f' g' jO
    ∃ (I : pullback g' s ≅ pullback g s₀) (J : pullback f' s ≅ pullback f s₀),
      IsOpenImmersion j₀.val ∧ IsOpenImmersion j₁.val ∧
      I.hom ≫ j₀.val = j₁.val ≫ J.hom ∧
      J.hom ≫ pullback.fst f s₀ = pullback.fst f' s ≫ pullback.fst f a ∧
      J.hom ≫ pullback.snd f s₀ = pullback.snd f' s ≫ β := by
  intro a s₀ s β g f' g' jR jO j₀ j₁
  obtain ⟨I, hI₁, hI₂⟩ := exists_geometricResidueFiberIso_of_completionResidueSquare i φ e h g
  obtain ⟨J, hJ₁, hJ₂⟩ := exists_geometricResidueFiberIso_of_completionResidueSquare i φ e h f
  let : IsOpenImmersion jR.val := inferInstanceAs (IsOpenImmersion j)
  let : IsOpenImmersion jO.val := isOpenImmersion_fibreRestrictAlong a f g jR
  refine ⟨I, J, isOpenImmersion_fibreRestrictAlong s₀ f g jR,
    isOpenImmersion_fibreRestrictAlong s f' g' jO, ?_, hJ₁, hJ₂⟩
  apply pullback.hom_ext
  · change (I.hom ≫ j₀.val) ≫ pullback.fst f s₀ =
      (j₁.val ≫ J.hom) ≫ pullback.fst f s₀
    rw [Category.assoc, Category.assoc, hJ₁]
    rw [fibreRestrictAlong_coe_comp_fst, ← Category.assoc I.hom, hI₁]
    rw [← Category.assoc j₁.val, fibreRestrictAlong_coe_comp_fst]
    rw [Category.assoc (pullback.fst g' s) jO.val,
      fibreRestrictAlong_coe_comp_fst a f g jR]
    exact Category.assoc _ _ _
  · change (I.hom ≫ j₀.val) ≫ pullback.snd f s₀ =
      (j₁.val ≫ J.hom) ≫ pullback.snd f s₀
    rw [Category.assoc, Category.assoc, hJ₂]
    rw [fibreRestrictAlong_coe_comp_snd, hI₂]
    rw [← Category.assoc j₁.val, fibreRestrictAlong_coe_comp_snd]

end EtaleFundamentalGroups

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.GeometricFiber.ProperFieldBaseChange
public import Nyll.SchemeTheory.FiniteEtale.BaseChange.PullbackComposition

/-! # The geometric closed fibre across completion of the strict stalk -/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsLocalRing

namespace EtaleFundamentalGroups

universe u

/-- The closed fibre over the completed strict DVR identifies with the
original geometric closed fibre via the actual residue-field comparison.
The isomorphism retains the original family projection. -/
theorem exists_geometricResidueFiberIso_of_completionResidueSquare
    {R O k : Type u} [CommRing R] [CommRing O] [IsLocalRing O] [Field k]
    (i : R →+* O) (φ : R →+* k) (e : ResidueField O ≃+* k)
    (h : e.toRingHom.comp ((residue O).comp i) = φ)
    {X : Scheme.{u}} (f : X ⟶ Spec (.of R)) :
    let a := Spec.map (CommRingCat.ofHom i)
    let s₀ := Spec.map (CommRingCat.ofHom φ)
    let s := Spec.map (CommRingCat.ofHom (residue O))
    let β := Spec.map (CommRingCat.ofHom e.symm.toRingHom)
    let f' := pullback.snd f a
    ∃ J : pullback f' s ≅ pullback f s₀,
      J.hom ≫ pullback.fst f s₀ = pullback.fst f' s ≫ pullback.fst f a ∧
      J.hom ≫ pullback.snd f s₀ = pullback.snd f' s ≫ β := by
  intro a s₀ s β f'
  have hRing : (residue O).comp i = e.symm.toRingHom.comp φ := by
    apply RingHom.ext
    intro z
    exact (e.symm_apply_apply (residue O (i z))).symm.trans
      (congrArg e.symm (RingHom.congr_fun h z))
  have hBase : s ≫ a = β ≫ s₀ := by
    change Spec.map (CommRingCat.ofHom (residue O)) ≫ Spec.map (CommRingCat.ofHom i) =
      Spec.map (CommRingCat.ofHom e.symm.toRingHom) ≫ Spec.map (CommRingCat.ofHom φ)
    rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp,
      hRing]
  let g := pullback.fst f' s ≫ pullback.fst f a
  let p := pullback.snd f' s
  have hWhole : IsPullback g p f (β ≫ s₀) :=
    hBase ▸ (IsPullback.of_hasPullback f' s).paste_horiz (IsPullback.of_hasPullback f a)
  let h₀ := IsPullback.of_hasPullback f s₀
  let q := h₀.lift g (p ≫ β) (hWhole.w.trans (Category.assoc _ _ _).symm)
  have hq₁ : q ≫ pullback.fst f s₀ = g := h₀.lift_fst _ _ _
  have hq₂ : q ≫ pullback.snd f s₀ = p ≫ β := h₀.lift_snd _ _ _
  have hq : IsPullback q p (pullback.snd f s₀) β := by
    apply IsPullback.of_right (p := hq₂) (t := h₀)
    rw [hq₁]
    exact hWhole
  let e₀ := Scheme.Spec.mapIso e.symm.toCommRingCatIso.op
  let : IsIso β := inferInstanceAs (IsIso e₀.hom)
  have : IsIso q := by
    rw [← hq.isoPullback_hom_fst]
    infer_instance
  exact ⟨asIso q, hq₁, hq₂⟩

end EtaleFundamentalGroups

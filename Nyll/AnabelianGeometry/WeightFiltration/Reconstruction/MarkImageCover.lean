/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.MarkedIsomorphismAtSections

/-! # Covering all images of a single marked point -/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace AnabelianGeometry.WeightFiltration

/-- Every possible image of the source mark over this base point is the
specialization of a member of the given family of target sections. -/
@[expose] def MarkImageCover {B C D S : Scheme} {I : Type}
    (c : C ⟶ B) (d : D ⟶ B) (m : B ⟶ C) (n : I → (B ⟶ D)) (s : S ⟶ B) : Prop :=
  ∀ y : S ⟶ D, y ≫ d = s → MarkedIsomorphismAt c d s (s ≫ m) y → ∃ i, y = s ≫ n i

/-- It suffices to cover images after passage to an epimorphic point,
in particular after identifying the residue field with a prime field. -/
theorem MarkImageCover.of_epi {B C D S T : Scheme} {I : Type}
    {c : C ⟶ B} {d : D ⟶ B} {m : B ⟶ C} {n : I → (B ⟶ D)} {s : S ⟶ B} {t : T ⟶ B}
    (e : T ⟶ S) [Epi e] (he : e ≫ s = t) (h : MarkImageCover c d m n t) :
    MarkImageCover c d m n s := by
  subst t
  intro y hy hW
  have hy' : (e ≫ y) ≫ d = e ≫ s := by rw [Category.assoc, hy]
  obtain ⟨i, hi⟩ := h (e ≫ y) hy' (by rw [Category.assoc]; exact hW.comp e)
  exact ⟨i, (cancel_epi e).mp (hi.trans (Category.assoc _ _ _))⟩

/-- If the points over a coefficient extension are covered on the original
target, their unique lifts to the base-changed target are covered as well. -/
theorem markImageCover_of_cartesian
    {B C D B' C' D' S : Scheme} {I : Type}
    {c : C ⟶ B} {d : D ⟶ B} {m : B ⟶ C} {n : I → (B' ⟶ D)}
    {c' : C' ⟶ B'} {d' : D' ⟶ B'} {m' : B' ⟶ C'} {n' : I → (B' ⟶ D')}
    {r : B' ⟶ B} {u : C' ⟶ C} {v : D' ⟶ D} (s : S ⟶ B')
    (hc : IsPullback u c' c r) (hd : IsPullback v d' d r)
    (hm' : m' ≫ c' = 𝟙 _) (hn' : ∀ i, n' i ≫ d' = 𝟙 _)
    (hu : m' ≫ u = r ≫ m) (hv : ∀ i, n' i ≫ v = n i)
    (h : ∀ y : S ⟶ D, y ≫ d = s ≫ r →
      MarkedIsomorphismAt c d (y ≫ d) ((y ≫ d) ≫ m) y → ∃ i, y = s ≫ n i) :
    MarkImageCover c' d' m' n' s := by
  intro y hy hW
  have he : (y ≫ v) ≫ d = s ≫ r := by
    rw [Category.assoc, hd.w, ← Category.assoc, hy]
  have hm : (s ≫ m') ≫ c' = s := by rw [Category.assoc, hm', Category.comp_id]
  have hW' := (MarkedIsomorphismAt.baseChange_iff hc.flip hd.flip hm hy).mp hW
  obtain ⟨i, hi⟩ := h (y ≫ v) he (by
    rw [he, Category.assoc]
    rw [Category.assoc, hu] at hW'
    exact hW')
  refine ⟨i, hd.hom_ext ?_ ?_⟩
  · rw [hi, Category.assoc, hv]
  · rw [hy, Category.assoc, hn', Category.comp_id]

/-- The epimorphism supplied by a residue-field identification gives the
same image cover for a valuation-ring coefficient map. -/
theorem markImageCover_of_primeField
    {R A : Type} [CommRing R] [CommRing A] [IsLocalRing A] {p : ℕ} [Fact p.Prime]
    {C D : Scheme} {I : Type}
    {c : C ⟶ Spec (.of R)} {d : D ⟶ Spec (.of R)} {m : Spec (.of R) ⟶ C}
    {n : I → (Spec (.of R) ⟶ D)}
    (η : R →+* A) (e : IsLocalRing.ResidueField A ≃+* ZMod p) {r : R} (hr : IsUnit (η r))
    (h : ∀ χ : R →+* ZMod p, χ r ≠ 0 → MarkImageCover c d m n (Spec.map (CommRingCat.ofHom χ))) :
    MarkImageCover c d m n
      (Spec.map (CommRingCat.ofHom (IsLocalRing.residue A)) ≫ Spec.map (CommRingCat.ofHom η)) := by
  let ρ := IsLocalRing.residue A
  let χ := e.toRingHom.comp (ρ.comp η)
  let J := Scheme.Spec.mapIso e.toCommRingCatIso.op
  have hχ : χ r ≠ 0 := ((hr.map ρ).map e.toRingHom).ne_zero
  refine MarkImageCover.of_epi J.hom ?_ (h χ hχ)
  change Spec.map (CommRingCat.ofHom e.toRingHom) ≫
    Spec.map (CommRingCat.ofHom ρ) ≫ Spec.map (CommRingCat.ofHom η) = _
  unfold χ
  rw [CommRingCat.ofHom_comp, CommRingCat.ofHom_comp, Spec.map_comp, Spec.map_comp]

end AnabelianGeometry.WeightFiltration

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.PullbackCarrier
public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Nyll.AlgebraicCurves.RelativeDivisors.Cartier.RelEffCartierDiv
public import Nyll.AlgebraicCurves.RelativeDivisors.Support.RelEffCartierDivSupportedIn
public import Nyll.AlgebraicCurves.RelativeDivisors.Support.SourceOpenRestriction

/-! # Extending a finite divisor across a product inclusion -/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.RelEffCartierDiv

section Extension

variable {C S X B T : Scheme.{u}} {c : C ⟶ S} {t : T ⟶ S}
    {x : X ⟶ B} {b : T ⟶ B} {n : ℕ}

theorem map_comap_of_support_in_range {Y Z : Scheme.{u}} (I : Y.IdealSheafData)
    (j : Z ⟶ Y) [IsOpenImmersion j] (inside : (I.support : Set Y) ⊆ Set.range j) :
    (I.comap j).map j = I := by
  obtain ⟨e, fac⟩ := I.exists_iso_subscheme_comap_of_support_subset_range j inside
  change ((I.comap j).subschemeι ≫ j).ker = I
  rw [← fac, Scheme.Hom.ker_comp_of_isIso, I.ker_subschemeι]

/-- The identity square obtained by lifting through the open immersion
identifies the ideal on the open part scheme-theoretically. -/
theorem comap_map_of_closed_image {Y Z : Scheme.{u}} (J : Z.IdealSheafData)
    (j : Z ⟶ Y) [IsOpenImmersion j] [IsClosedImmersion (J.subschemeι ≫ j)] :
    (J.map j).comap j = J := by
  have range : Set.range (J.subschemeι ≫ j) ⊆ Set.range j :=
    fun _ ⟨z, hz⟩ => ⟨J.subschemeι z, hz⟩
  have sq := IsOpenImmersion.isPullback_lift_id (J.subschemeι ≫ j) j range
  have lift : IsOpenImmersion.lift j (J.subschemeι ≫ j) range = J.subschemeι :=
    (cancel_mono j).mp (IsOpenImmersion.lift_fac _ _ _)
  rw [lift] at sq
  change (J.subschemeι ≫ j).ker.comap j = J
  rw [← Scheme.IdealSheafData.ker_fst_of_isClosedImmersion,
    ← sq.isoPullback_inv_fst, Scheme.Hom.ker_comp_of_isIso, J.ker_subschemeι]

theorem support_map_subset_range {Y Z : Scheme.{u}} (J : Z.IdealSheafData)
    (j : Z ⟶ Y) [IsClosedImmersion (J.subschemeι ≫ j)] :
    ((J.map j).support : Set Y) ⊆ Set.range j := by
  change ((J.subschemeι ≫ j).ker.support : Set Y) ⊆ Set.range j
  rw [Scheme.Hom.support_ker, (J.subschemeι ≫ j).isClosedEmbedding.isClosed_range.closure_eq]
  exact fun _ ⟨z, hz⟩ => ⟨J.subschemeι z, hz⟩

theorem closed_image_over_separated [IsSeparated c] (D : RelEffCartierDiv x n b)
    (j : pullback x b ⟶ pullback c t) [Mono j]
    (snd : j ≫ pullback.snd c t = pullback.snd x b) :
    IsClosedImmersion (D.I.subschemeι ≫ j) := by
  have finite := D.isFinite
  rw [← snd, ← Category.assoc] at finite
  exact (IsClosedImmersion.iff_isFinite_and_mono _).mpr
    ⟨MorphismProperty.of_postcomp (W := @IsFinite) (W' := @IsSeparated)
      _ (pullback.snd c t) inferInstance finite, mono_comp _ _⟩

/-- Transfer the finite flat family along its identification with the closed image. -/
noncomputable def extendAcross (D : RelEffCartierDiv x n b) (c : C ⟶ S) (t : T ⟶ S)
    (j : pullback x b ⟶ pullback c t) [IsClosedImmersion (D.I.subschemeι ≫ j)]
    (snd : j ≫ pullback.snd c t = pullback.snd x b) : RelEffCartierDiv c n t := by
  let p := D.I.subschemeι ≫ j
  refine transportIdeal D c t (D.I.map j) (asIso p.toImage).symm ?_
  apply (cancel_epi p.toImage).mp
  change p.toImage ≫ p.imageι ≫ pullback.snd c t =
    p.toImage ≫ inv p.toImage ≫ D.I.subschemeι ≫ pullback.snd x b
  rw [IsIso.hom_inv_id_assoc, ← Category.assoc, Scheme.Hom.toImage_imageι]
  exact (Category.assoc _ _ _).trans (congrArg (D.I.subschemeι ≫ ·) snd)

end Extension

theorem exists_supportedIn_comap_eq_of_isSeparated
    {𝒳 S : Scheme.{u}} {c : 𝒳 ⟶ S} [IsSeparated c] (U : 𝒳.Opens) {r : ℕ} {T : Scheme.{u}} {g : T ⟶
      S}
    (D : RelEffCartierDiv (U.ι ≫ c) r g) :
    ∃ D' : RelEffCartierDiv c r g, D'.SupportedIn U ∧
      D'.I.comap (pullback.map (U.ι ≫ c) g c g U.ι (𝟙 T) (𝟙 S) (Category.comp_id (U.ι ≫ c))
        ((Category.comp_id g).trans (Category.id_comp g).symm)) = D.I ∧
      D'.I = D.I.map (pullback.map (U.ι ≫ c) g c g U.ι (𝟙 T) (𝟙 S) (Category.comp_id (U.ι ≫ c))
        ((Category.comp_id g).trans (Category.id_comp g).symm)) := by
  let j := openProdMap c U g
  have closed : IsClosedImmersion (D.I.subschemeι ≫ j) :=
    closed_image_over_separated D j (openProdMap_snd c U g)
  refine ⟨extendAcross D c g j (openProdMap_snd c U g), ?_, comap_map_of_closed_image D.I j, rfl⟩
  have range := support_map_subset_range D.I (openProdMap c U g)
  rw [range_openProdMap] at range
  exact range

end AlgebraicGeometry.RelEffCartierDiv

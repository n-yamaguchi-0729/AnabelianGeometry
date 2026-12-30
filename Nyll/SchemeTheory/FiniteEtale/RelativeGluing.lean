/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.Gluing
public import Mathlib.AlgebraicGeometry.PullbackCarrier
public import Mathlib.AlgebraicGeometry.Morphisms.Basic
public import Nyll.SchemeTheory.FiniteEtale.Basic

/-!
# Finite étale descent along pairwise overlaps

The present construction works with actual pairwise overlaps of arbitrary open
covers, without a locally directed structure on the cover index.
-/

@[expose] public section

noncomputable section
universe u
open CategoryTheory Limits AlgebraicGeometry
namespace AlgebraicGeometry.Scheme.GlueData

/-- Gluing finite étale pieces over their actual pairwise overlaps constructs
a finite étale scheme over the covered base, together with all local pullback squares. -/
theorem exists_finiteEtale_gluedToBase
    (D : Scheme.GlueData.{u}) (S : Scheme.{u})
    (U : D.J → Scheme.{u}) (u : ∀ i, U i ⟶ S)
    [∀ i, IsOpenImmersion (u i)]
    (hu : ∀ s : S, ∃ (i : D.J) (x : U i), u i x = s)
    (y : ∀ i, D.U i ⟶ U i) [∀ i, IsFiniteEtale (y i)]
    (ℓ : ∀ i j, D.V (i, j) ⟶ U j)
    (hV : ∀ i j, IsPullback (D.f i j) (ℓ i j) (y i ≫ u i) (u j))
    (ht : ∀ i j, D.t i j ≫ D.f j i ≫ y j = ℓ i j) :
    ∃ q : D.glued ⟶ S, IsFiniteEtale q ∧
      ∀ i, IsPullback (y i) (D.ι i) (u i) q := by
  have hcompat (a : D.J × D.J) :
      D.diagram.fst a ≫ (y a.1 ≫ u a.1) =
        D.diagram.snd a ≫ (y a.2 ≫ u a.2) := by
    rcases a with ⟨i, j⟩
    change D.f i j ≫ (y i ≫ u i) = (D.t i j ≫ D.f j i) ≫ (y j ≫ u j)
    rw [(hV i j).w, ← ht i j]
    simp only [Category.assoc]
  let q : D.glued ⟶ S :=
    Multicoequalizer.desc D.diagram S (fun i ↦ y i ≫ u i) hcompat
  have hq (i : D.J) : D.ι i ≫ q = y i ≫ u i :=
    Multicoequalizer.π_desc D.diagram S (fun i ↦ y i ≫ u i) hcompat i
  have hPB (i : D.J) : IsPullback (y i) (D.ι i) (u i) q := by
    apply IsOpenImmersion.isPullback _ _ _ _ (hq i)
    apply le_antisymm
    · intro x hx
      obtain ⟨j, z, rfl⟩ := D.ι_jointly_surjective x
      obtain ⟨v, hv⟩ : q (D.ι j z) ∈ Set.range (u i) := hx
      have base : (y j ≫ u j) z = u i v :=
        (congrArg (fun k : D.U j ⟶ S => k z) (hq j).symm).trans hv.symm
      obtain ⟨w, hw, _⟩ := Scheme.exists_preimage_of_isPullback (hV j i) z v base
      refine ⟨D.f i j (D.t j i w), ?_⟩
      exact (congrArg (fun k : D.V (j, i) ⟶ D.glued => k w)
        (D.glue_condition j i)).trans (congrArg (D.ι j) hw)
    · intro x hx
      obtain ⟨z, rfl⟩ : x ∈ Set.range (D.ι i) := hx
      exact ⟨y i z, congrArg (fun k : D.U i ⟶ S => k z) (hq i).symm⟩
  let 𝒰 : S.OpenCover :=
    { I₀ := D.J
      X := U
      f := u
      mem₀ := by
        rw [Scheme.presieve₀_mem_precoverage_iff]
        exact ⟨hu, inferInstance⟩ }
  have hLocal : IsZariskiLocalAtTarget (@IsFiniteEtale : MorphismProperty Scheme.{u}) :=
    ((HasAffineProperty.iff
      (P := (@IsFiniteEtale : MorphismProperty Scheme.{u}))
      (Q := affineAnd RingHom.FiniteEtale)).mp inferInstance).1
  refine ⟨q, IsZariskiLocalAtTarget.of_openCover (P := @IsFiniteEtale) 𝒰 ?_, hPB⟩
  intro i
  change IsFiniteEtale (Limits.pullback.snd q (u i))
  rw [← (hPB i).flip.isoPullback_inv_snd]
  let : MorphismProperty.RespectsIso (@IsFiniteEtale : MorphismProperty Scheme.{u}) :=
    hLocal.toRespects
  exact (MorphismProperty.cancel_left_of_respectsIso (@IsFiniteEtale : MorphismProperty Scheme.{u})
    (hPB i).flip.isoPullback.inv (y i)).mpr inferInstance

end AlgebraicGeometry.Scheme.GlueData

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.Morphisms.ChowDatum
public import Mathlib.RingTheory.TensorProduct.Basic
import StacksFrontier.AlgebraicGeometry.ProjBaseChange.IsIso
import StacksFrontier.AlgebraicGeometry.SegreProdIso.Main
import StacksFrontier.AlgebraicGeometry.Segre.Basic
import StacksFrontier.AlgebraicGeometry.Limits.ChowLemmaNoetherian0200

/-!
# Segre conversion for a projective Chow datum

Transport each polynomial projective space to the Stacks relative model.
The binary Segre embedding (Stacks Tag 01WD) then works over the original
base ring. Only the ambient embedding changes.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

attribute [local instance] MvPolynomial.gradedAlgebra

namespace ProjSpace

open Stacks.AlgebraicGeometry.ProjBaseChange

variable (R : Type u) [CommRing R]

private theorem exists_product_embedding {m : ℕ} (e : Fin m → ℕ) :
    ∃ (n : ℕ) (i : prodOver R e ⟶ projectiveSpaceOver n (Spec (.of R))),
      IsClosedImmersion i ∧
        i ≫ (projectiveSpaceOver n (Spec (.of R)) ↘ Spec (.of R)) = prodOverπ R e := by
  induction m with
  | zero =>
    obtain ⟨n, i, hi, w⟩ := hasAffineProjectiveImmersions_of_isAffine (Spec (.of R))
      (Spec (.of R)) (𝟙 _) inferInstance inferInstance
    exact ⟨n, i, isClosedImmersion_of_mono_of_isProper_of_comp (𝟙 _) _ i w, w⟩
  | succ m ih =>
    obtain ⟨n, i, hi, w⟩ := ih (e ∘ Fin.succ)
    let a := (polynomialComparison R (e 0)).iso
    have h : π R (e 0) = a.inv ≫ (projectiveSpaceOver (e 0) (Spec (.of R)) ↘ Spec (.of R)) :=
      ((Iso.inv_comp_eq a).mpr (polynomialComparison_over R (e 0)).symm).symm
    obtain ⟨s, hs, ws⟩ :=
      Stacks.AlgebraicGeometry.SegreProdIso.exists_segreEmbedding (e 0) n (Spec (.of R))
    let j := pullback.map (π R (e 0)) (prodOverπ R (e ∘ Fin.succ))
      (projectiveSpaceOver (e 0) (Spec (.of R)) ↘ Spec (.of R))
      (projectiveSpaceOver n (Spec (.of R)) ↘ Spec (.of R))
      a.inv i (𝟙 _) ((Category.comp_id _).trans h) ((Category.comp_id _).trans w.symm)
    have : MorphismProperty.IsStableUnderComposition @IsClosedImmersion :=
      (inferInstance :
         MorphismProperty.IsMultiplicative @IsClosedImmersion).toIsStableUnderComposition
    have : IsClosedImmersion j := MorphismProperty.pullbackMap (P := @IsClosedImmersion)
      (inferInstanceAs (IsClosedImmersion a.inv)) hi h w.symm
    refine ⟨_, j ≫ s, IsClosedImmersion.comp j s, ?_⟩
    change _ = pullback.fst (π R (e 0)) (prodOverπ R (e ∘ Fin.succ)) ≫ π R (e 0)
    dsimp only [j, pullback.map]
    erw [Category.assoc, ws, ← Category.assoc, pullback.lift_fst, Category.assoc, ← h]
    rfl

end ProjSpace

variable {R : Type u} [CommRing R] {V : Scheme.{u}} (π : V ⟶ Spec (.of R))

private theorem projectiveDatum (D : ChowDatum π) :
    ∃ E : ChowDatumProj π, E.V' = D.V' ∧ (IsIntegral D.V' → IsIntegral E.V') ∧
      (Surjective D.p → Surjective E.p) := by
  obtain ⟨n, i, hi, wi⟩ := ProjSpace.exists_product_embedding R D.e
  let a := (Stacks.AlgebraicGeometry.ProjBaseChange.polynomialComparison R n).iso
  have ha : a.hom ≫ ProjSpace.π R n =
      (projectiveSpaceOver n (Spec (.of R)) ↘ Spec (.of R)) :=
    ProjSpace.polynomialComparison_over R n
  have hd := D.hι_closed
  let E : ChowDatumProj π :=
    { toChowModificationData := D.toChowModificationData
      Nd := n
      ιN := D.ι ≫ i ≫ a.hom
      hp_proper := D.hp_proper
      hιN_closed := by infer_instance
      hoverN := by
        rw [Category.assoc, Category.assoc, ha, wi, D.hover]
      hp_isoU := D.hp_isoU }
  exact ⟨E, rfl, fun h ↦ h, fun h ↦ h⟩

/-- Every product embedding gives a projective embedding of the same modification. -/
theorem ChowDatumProj.nonempty_of (h : Nonempty (ChowDatum π)) :
    Nonempty (ChowDatumProj π) := by
  obtain ⟨D⟩ := h
  obtain ⟨E, _⟩ := projectiveDatum π D
  exact ⟨E⟩

end AlgebraicGeometry

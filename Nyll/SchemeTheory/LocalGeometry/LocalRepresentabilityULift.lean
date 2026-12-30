/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.CategoryTheory.MorphismProperty.Representable
public import Mathlib.AlgebraicGeometry.GluingOneHypercover
public import Mathlib.CategoryTheory.Sites.LocallyBijective
public import Mathlib.CategoryTheory.Sites.LocallyInjective
public import Mathlib.CategoryTheory.Limits.Shapes.Products
public import Mathlib.Tactic.Simps.Basic
public import Mathlib.Tactic.CategoryTheory.Reassoc
public import Mathlib.CategoryTheory.Category.Basic

import Mathlib.CategoryTheory.Limits.Types.Pullbacks
import Mathlib.CategoryTheory.Limits.Yoneda

/-! # Open atlases for sheaves in a larger universe

On a triple intersection we construct the new pair of charts over the middle chart.
A single monomorphism into the original sheaf detects the cocycle. Pointwise comparison
on intersections of open neighbourhoods then proves uniqueness of every glued point.
-/

@[expose] public section

universe w v u

open CategoryTheory Category Limits Opposite

namespace CategoryTheory.MorphismProperty

variable {C : Type u} [Category.{v} C] (P : MorphismProperty C)

/-- Test a property on base changes along lifted representables. -/
abbrev presheafULift : MorphismProperty (Cᵒᵖ ⥤ Type (max w v)) := P.relative uliftYoneda.{w}

lemma presheafULift_monomorphisms_le_monomorphisms :
    presheafULift.{w} (monomorphisms C) ≤ monomorphisms _ := by
  intro F G f hf
  apply (NatTrans.mono_iff_mono_app f).mpr
  rintro ⟨X⟩
  apply (CategoryTheory.mono_iff_injective _).mpr
  intro a b same
  let g : uliftYoneda.{w}.obj X ⟶ G := uliftYonedaEquiv.symm (f.app (Opposite.op X) a)
  have cart := (hf.rep.isPullback g).map ((evaluation Cᵒᵖ (Type (max w v))).obj (Opposite.op X))
  have lift (c : F.obj (Opposite.op X)) (hc : f.app (Opposite.op X) c = f.app (Opposite.op X) a) :
      ∃ t : X ⟶ hf.rep.pullback g, (hf.rep.fst g).app (Opposite.op X) ⟨t⟩ = c ∧
        t ≫ hf.rep.snd g = 𝟙 X := by
    obtain ⟨t, e, u⟩ := Types.exists_of_isPullback cart c ⟨𝟙 X⟩
      (hc.trans ((uliftYonedaEquiv.{w} (X := X) (F := G)).apply_symm_apply _).symm)
    exact ⟨t.down, e, congrArg ULift.down u⟩
  obtain ⟨i, hi, pi⟩ := lift a rfl
  obtain ⟨j, hj, pj⟩ := lift b same.symm
  have : Mono (hf.rep.snd g) := hf.property_snd g
  rw [← hi, ← hj, (cancel_mono (hf.rep.snd g)).mp (pi.trans pj.symm)]

end CategoryTheory.MorphismProperty

namespace AlgebraicGeometry.Scheme.LocalRepresentabilityULift

variable {F : Sheaf Scheme.zariskiTopology.{u} (Type (max w u))}
  {ι : Type u} {X : ι → Scheme.{u}}
  {f : (i : ι) → uliftYoneda.{w}.obj (X i) ⟶ F.obj}
  (hf : ∀ i, MorphismProperty.presheafULift.{w} @IsOpenImmersion (f i))
  (i j k : ι)

open Functor.relativelyRepresentable

lemma chart_open : IsOpenImmersion ((hf j).rep.snd (f i)) := (hf j).property_snd (f i)

include hf in
theorem chart_mono : Mono (f i) :=
  MorphismProperty.presheafULift_monomorphisms_le_monomorphisms _
    (MorphismProperty.relative_monotone IsOpenImmersion.le_monomorphisms _ (hf i))

lemma compare {T : Scheme.{u}} (a : T ⟶ (hf j).rep.pullback (f i)) :
    uliftYoneda.{w}.map (a ≫ (hf j).rep.fst' (f i)) ≫ f j =
      uliftYoneda.{w}.map (a ≫ (hf j).rep.snd (f i)) ≫ f i := by
  rw [Functor.map_comp, Functor.map_comp, assoc, assoc, ((hf j).rep.isPullback' (f i)).w]

/-- Change the distinguished chart on a triple overlap using two ordinary pullbacks. -/
noncomputable def tripleRotation :
    pullback ((hf j).rep.snd (f i)) ((hf k).rep.snd (f i)) ⟶
      pullback ((hf k).rep.snd (f j)) ((hf i).rep.snd (f j)) := by
  let a := pullback.fst ((hf j).rep.snd (f i)) ((hf k).rep.snd (f i))
  let b := pullback.snd ((hf j).rep.snd (f i)) ((hf k).rep.snd (f i))
  have compat : uliftYoneda.{w}.map (b ≫ (hf k).rep.fst' (f i)) ≫ f k =
      uliftYoneda.{w}.map (a ≫ (hf j).rep.fst' (f i)) ≫ f j := by
    rw [compare hf i k, compare hf i j, show a ≫ (hf j).rep.snd (f i) =
      b ≫ (hf k).rep.snd (f i) from pullback.condition]
  exact pullback.lift ((hf k).rep.lift' _ _ compat)
    (a ≫ (hf j).rep.symmetry (hf i).rep)
    (by rw [lift'_snd, assoc, symmetry_snd])

lemma rotate_chart :
    uliftYoneda.{w}.map (tripleRotation hf i j k) ≫
        uliftYoneda.{w}.map (pullback.snd ((hf k).rep.snd (f j)) ((hf i).rep.snd (f j)) ≫
          (hf i).rep.snd (f j)) ≫ f j =
      uliftYoneda.{w}.map (pullback.snd ((hf j).rep.snd (f i)) ((hf k).rep.snd (f i)) ≫
        (hf k).rep.snd (f i)) ≫ f i := by
  rw [← assoc, ← Functor.map_comp, ← assoc]
  unfold tripleRotation
  rw [pullback.lift_snd, assoc, symmetry_snd, compare hf, pullback.condition]

/-- The chart over i cut out by j is the second leg of the base change of j. -/
@[simps]
noncomputable def glueData : GlueData where
  J := ι
  U := X
  V ij := (hf ij.2).rep.pullback (f ij.1)
  f i j := (hf j).rep.snd (f i)
  f_open := chart_open hf
  f_mono i j := by
    have := chart_open hf i j
    exact IsOpenImmersion.mono _
  f_id i := by
    have := chart_open hf i i
    have : IsSplitEpi ((hf i).rep.snd (f i)) :=
      IsSplitEpi.mk' ⟨(hf i).rep.lift' (𝟙 _) (𝟙 _) rfl, (hf i).rep.lift'_snd _ _ _⟩
    exact isIso_of_mono_of_isSplitEpi _
  t i j := (hf j).rep.symmetry (hf i).rep
  t_id i := by
    have := chart_open hf i i
    apply (cancel_mono ((hf i).rep.snd (f i))).mp
    rw [symmetry_snd, Category.id_comp]
    have := chart_mono hf i
    apply uliftYoneda.{w}.map_injective
    exact (cancel_mono (f i)).mp ((hf i).rep.isPullback' (f i)).w
  t' := tripleRotation hf
  t_fac _ _ _ := pullback.lift_snd _ _ _
  cocycle i j k := by
    have := chart_open hf i j
    have := chart_open hf i k
    have := chart_mono hf i
    let p := pullback.snd ((hf j).rep.snd (f i)) ((hf k).rep.snd (f i)) ≫ (hf k).rep.snd (f i)
    apply (cancel_mono p).mp
    apply uliftYoneda.{w}.map_injective
    apply (cancel_mono (f i)).mp
    rw [Category.id_comp, Functor.map_comp, Functor.map_comp, Functor.map_comp]
    simp only [p, assoc, rotate_chart]

lemma overlaps :
    F.obj.map ((glueData hf).f i j).op (uliftYonedaEquiv (f i)) =
      F.obj.map (((glueData hf).f j i).op ≫ ((glueData hf).t i j).op)
        (uliftYonedaEquiv (f j)) := by
  erw [← op_comp, glueData_f, glueData_f, glueData_t, symmetry_snd]
  erw [uliftYonedaEquiv_naturality, uliftYonedaEquiv_naturality, Quiver.Hom.unop_op,
    Quiver.Hom.unop_op, ((hf j).rep.isPullback' (f i)).w]
  rfl

/-- The glued atlas section as a morphism of sheaves. -/
noncomputable def atlasComparison :
    (GrothendieckTopology.uliftYoneda.{w} zariskiTopology).obj (glueData hf).glued ⟶ F :=
  ⟨uliftYonedaEquiv.symm ((glueData hf).sheafValGluedMk
    (fun i => uliftYonedaEquiv (f i)) (overlaps hf))⟩

lemma restrict_chart :
    uliftYoneda.{w}.map ((glueData hf).ι i) ≫ (atlasComparison hf).hom = f i := by
  apply uliftYonedaEquiv.injective
  erw [uliftYonedaEquiv_comp, uliftYonedaEquiv_uliftYoneda_map]
  exact (glueData hf).sheafValGluedMk_val _ (overlaps hf) i

lemma agree_on_overlap {U : Scheme.{u}} {i j : ι} (a : U ⟶ X i) (b : U ⟶ X j)
    (h : uliftYoneda.{w}.map a ≫ f i = uliftYoneda.{w}.map b ≫ f j) :
    a ≫ (glueData hf).ι i = b ≫ (glueData hf).ι j := by
  have res := congrArg (fun t => (hf j).rep.lift' b a h.symm ≫ t)
    ((glueData hf).glue_condition i j)
  simp only [glueData_t, glueData_f] at res
  erw [symmetry_snd_assoc, lift'_fst_assoc, lift'_snd_assoc] at res
  exact res.symm

theorem distinguish {T : Scheme.{u}} (a b : T ⟶ (glueData hf).glued)
    (eq : uliftYoneda.{w}.map a ≫ (atlasComparison hf).hom =
      uliftYoneda.{w}.map b ≫ (atlasComparison hf).hom) : a = b := by
  let C := (glueData hf).openCover
  apply Scheme.hom_ext_of_forall
  intro t
  let i := C.idx (a t)
  let j := C.idx (b t)
  have : IsOpenImmersion ((glueData hf).ι i) := C.map_prop i
  have : IsOpenImmersion ((glueData hf).ι j) := C.map_prop j
  let V := a ⁻¹ᵁ ((glueData hf).ι i).opensRange ⊓ b ⁻¹ᵁ ((glueData hf).ι j).opensRange
  refine ⟨V, ⟨C.covers (a t), C.covers (b t)⟩, ?_⟩
  have ha : Set.range (V.ι ≫ a).base ⊆ Set.range ((glueData hf).ι i).base := by
    rintro _ ⟨v, rfl⟩
    exact v.property.1
  have hb : Set.range (V.ι ≫ b).base ⊆ Set.range ((glueData hf).ι j).base := by
    rintro _ ⟨v, rfl⟩
    exact v.property.2
  let x := IsOpenImmersion.lift ((glueData hf).ι i) (V.ι ≫ a) ha
  let y := IsOpenImmersion.lift ((glueData hf).ι j) (V.ι ≫ b) hb
  have left : x ≫ (glueData hf).ι i = V.ι ≫ a := IsOpenImmersion.lift_fac _ _ _
  have right : y ≫ (glueData hf).ι j = V.ι ≫ b := IsOpenImmersion.lift_fac _ _ _
  rw [← left, ← right]
  apply agree_on_overlap
  erw [← restrict_chart hf i,
    ← restrict_chart hf j, ← Functor.map_comp_assoc,
    ← Functor.map_comp_assoc, left, right, Functor.map_comp, Functor.map_comp, assoc, assoc, eq]

variable [hsurj : Presheaf.IsLocallySurjective Scheme.zariskiTopology (Sigma.desc f)]
include hsurj

theorem comparison_iso : IsIso (atlasComparison hf) := by
  refine (Sheaf.isLocallyBijective_iff_isIso _).mp ⟨?_, ?_⟩
  · apply (Sheaf.isLocallyInjective_iff_injective _).mpr
    rintro ⟨T⟩ ⟨a⟩ ⟨b⟩ h
    apply congrArg ULift.up
    apply distinguish hf
    apply uliftYonedaEquiv.injective
    exact h
  · let c := Sigma.desc (fun i => uliftYoneda.{w}.map ((glueData hf).ι i))
    have fac : c ≫ (atlasComparison hf).hom = Sigma.desc f := by
      apply Sigma.hom_ext
      intro i
      unfold c
      erw [Sigma.ι_comp_desc_assoc, Sigma.ι_comp_desc, restrict_chart]
    exact @Presheaf.isLocallySurjective_of_isLocallySurjective_fac
      _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ fac hsurj

/-- Evaluate the universal section glued from the chart sections. -/
noncomputable def representableBy : F.obj.RepresentableBy (glueData hf).glued := by
  have := comparison_iso hf
  exact (Functor.RepresentableBy.equivUliftYonedaIso.{w} _ _).symm
    ((sheafToPresheaf _ _).mapIso (asIso (atlasComparison hf)))

/-- Evaluation on a chart recovers its specified section. -/
lemma representableBy_ι (i : ι) :
    (representableBy hf).homEquiv ((glueData hf).ι i) = uliftYonedaEquiv (f i) :=
  (glueData hf).sheafValGluedMk_val _ (overlaps hf) i

include hf in
theorem isRepresentable : F.obj.IsRepresentable :=
  ⟨(glueData hf).glued, ⟨representableBy hf⟩⟩

end AlgebraicGeometry.Scheme.LocalRepresentabilityULift

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleCohomology.Classical.ConstantH1TwoOpenGluing
public import Mathlib.AlgebraicGeometry.Restrict

/-!
# Constant cohomology gluing on the original open intersection

The original scheme intersection square is also a pullback in the small etale site. Its
native cohomological gluing theorem therefore supplies a global class for classes whose
original `homOfLE` pullbacks agree. No comparison of restriction maps is assumed.
-/

@[expose] public section

noncomputable section

universe u

attribute [local instance] EtaleFundamentalGroups.Cohomology.smallEtaleHasExt

open AlgebraicGeometry CategoryTheory Limits Opposite
open EtaleFundamentalGroups.Cohomology

namespace EtaleCohomology

/-- Compatible original constant-coefficient classes on two covering opens glue to an
original global class, with the original inclusion pullbacks. -/
theorem exists_constantCohomology_twoOpen_gluing
    {X : Scheme.{u}} (U V : X.Opens) (hcover : U ⊔ V = ⊤)
    (A : AddCommGrpCat.{u}) (n : ℕ)
    (a : Sheaf.H.{u} ((constantSheaf U.toScheme.smallEtaleTopology AddCommGrpCat.{u}).obj A) n)
    (b : Sheaf.H.{u} ((constantSheaf V.toScheme.smallEtaleTopology AddCommGrpCat.{u}).obj A) n)
    (hab : constantCohomologyPullback
        (X.homOfLE (inf_le_left : U ⊓ V ≤ U)) A n a =
      constantCohomologyPullback (X.homOfLE (inf_le_right : U ⊓ V ≤ V)) A n b) :
    ∃ c : Sheaf.H.{u} ((constantSheaf X.smallEtaleTopology AddCommGrpCat.{u}).obj A) n,
      constantCohomologyPullback U.ι A n c = a ∧
        constantCohomologyPullback V.ι A n c = b := by
  let Ue : X.Etale := Scheme.Etale.mk U.ι
  let Ve : X.Etale := Scheme.Etale.mk V.ι
  let Oe : X.Etale := Scheme.Etale.mk (U ⊓ V).ι
  let Te : X.Etale := Scheme.Etale.mk (𝟙 X)
  let f : Ue ⟶ Te := MorphismProperty.Over.homMk U.ι (Category.comp_id _)
  let g : Ve ⟶ Te := MorphismProperty.Over.homMk V.ι (Category.comp_id _)
  let p₀ : Oe ⟶ Ue := MorphismProperty.Over.homMk
    (X.homOfLE (inf_le_left : U ⊓ V ≤ U)) (X.homOfLE_ι _)
  let p₁ : Oe ⟶ Ve := MorphismProperty.Over.homMk
    (X.homOfLE (inf_le_right : U ⊓ V ≤ V)) (X.homOfLE_ι _)
  have hfac : p₀ ≫ f = p₁ ≫ g := by
    apply MorphismProperty.Over.Hom.ext
    exact (X.homOfLE_ι (inf_le_left : U ⊓ V ≤ U)).trans
      (X.homOfLE_ι (inf_le_right : U ⊓ V ≤ V)).symm
  have hpb : IsPullback p₀ p₁ f g := by
    apply IsPullback.of_map (Scheme.Etale.forget X ⋙ CategoryTheory.Over.forget X) hfac
    exact isPullback_opens_inf U V
  let : Mono f := ⟨fun {Z} r s h => by
    apply MorphismProperty.Over.Hom.ext
    apply (cancel_mono U.ι).mp
    exact congrArg (fun k => k.left) h⟩
  let : Mono g := ⟨fun {Z} r s h => by
    apply MorphismProperty.Over.Hom.ext
    apply (cancel_mono V.ι).mp
    exact congrArg (fun k => k.left) h⟩
  have hc : ∀ w : Te.left, (∃ u, f.left u = w) ∨ (∃ v, g.left v = w) := by
    intro w
    have hw : w ∈ U ⊔ V := by rw [hcover]; trivial
    rcases hw with hw | hw
    · exact Or.inl ⟨⟨w, hw⟩, rfl⟩
    · exact Or.inr ⟨⟨w, hw⟩, rfl⟩
  let F := (constantSheaf X.smallEtaleTopology AddCommGrpCat.{u}).obj A
  let C := F.cohomologyPresheaf n
  let a' := (constantEtaleObjectCohomologyEquiv Ue A n).symm a
  let b' := (constantEtaleObjectCohomologyEquiv Ve A n).symm b
  have ha' : constantEtaleObjectCohomologyEquiv Ue A n a' = a :=
    (constantEtaleObjectCohomologyEquiv Ue A n).apply_symm_apply a
  have hb' : constantEtaleObjectCohomologyEquiv Ve A n b' = b :=
    (constantEtaleObjectCohomologyEquiv Ve A n).apply_symm_apply b
  have hlocal : C.map p₀.op a' = C.map p₁.op b' := by
    apply (constantEtaleObjectCohomologyEquiv Oe A n).injective
    rw [constantEtaleObjectCohomologyEquiv_restriction,
      constantEtaleObjectCohomologyEquiv_restriction]
    exact (congrArg (constantCohomologyPullback p₀.left A n) ha').trans
      (hab.trans (congrArg (constantCohomologyPullback p₁.left A n) hb').symm)
  have hnative : C.map (pullback.fst f g).op a' = C.map (pullback.snd f g).op b' := by
    apply (C.mapIso hpb.isoPullback.op).addCommGroupIsoToAddEquiv.injective
    have h₀ := congrArg (fun k : Oe ⟶ Ue => C.map k.op a') hpb.isoPullback_hom_fst
    have h₁ := congrArg (fun k : Oe ⟶ Ve => C.map k.op b') hpb.isoPullback_hom_snd
    simp only [op_comp, Functor.map_comp, ConcreteCategory.comp_apply] at h₀ h₁
    exact h₀.trans (hlocal.trans h₁.symm)
  have hab' : constantCohomologyPullback (pullback.fst f g).left A n a =
      constantCohomologyPullback (pullback.snd f g).left A n b := by
    have h := congrArg (constantEtaleObjectCohomologyEquiv (pullback f g) A n) hnative
    rw [constantEtaleObjectCohomologyEquiv_restriction,
      constantEtaleObjectCohomologyEquiv_restriction] at h
    exact (congrArg (constantCohomologyPullback (pullback.fst f g).left A n) ha').symm.trans
      (h.trans (congrArg (constantCohomologyPullback (pullback.snd f g).left A n) hb'))
  exact exists_constantCohomology_twoMono_gluing
    (MorphismProperty.Over.mkIdTerminal
      (show MorphismProperty Scheme.{u} from @Etale) X) f g hc A n a b hab'

end EtaleCohomology

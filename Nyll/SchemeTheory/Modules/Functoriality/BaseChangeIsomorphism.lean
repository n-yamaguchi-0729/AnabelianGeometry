/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.Modules.Functoriality.BaseChangeHom
import StacksFrontier.AlgebraicGeometry.AffineBaseChangeIso.Corner
import StacksFrontier.AlgebraicGeometry.AffineBaseChangeIso.Local
import StacksFrontier.AlgebraicGeometry.PushforwardRegularity.OpenBaseChange

/-!
# Invertibility of module base-change morphisms

The Stacks comparisons give invertibility over open immersions, under changes
of Cartesian model, and on an open cover of the new base.
-/

open Stacks.AlgebraicGeometry.AffinePushforward (baseChangeNatTrans)

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace

universe u

namespace AlgebraicGeometry.Scheme.Modules

open Stacks.AlgebraicGeometry.AffineBaseChangeIso
  (isIso_baseChangeNatTrans_of_cornerIso isIso_baseChangeNatTrans_of_cover)
open Stacks.AlgebraicGeometry.OpenBaseChange (isIso_baseChangeNatTrans_pullback)
open Stacks.AlgebraicGeometry.AffineBaseChangeLocality (isIso_baseChangeNatTrans_vcomp)

private theorem isIso_baseChange_of_source_and_base_iso {X T X₁ X₂ T₁ T₂ : Scheme.{u}}
    {π : X ⟶ T} {g₁ : X₁ ⟶ X} {g₂ : X₂ ⟶ X} {q₁ : X₁ ⟶ T₁} {q₂ : X₂ ⟶ T₂}
    {j₁ : T₁ ⟶ T} {j₂ : T₂ ⟶ T}
    (w₁ : g₁ ≫ π = q₁ ≫ j₁) (w₂ : g₂ ≫ π = q₂ ≫ j₂)
    (a : X₁ ≅ X₂) (c : T₁ ≅ T₂)
    (hg : a.hom ≫ g₂ = g₁) (hq : a.hom ≫ q₂ = q₁ ≫ c.hom) (hj : c.hom ≫ j₂ = j₁)
    (F : X.Modules) (H : IsIso ((baseChangeNatTrans w₂).app F)) :
    IsIso ((baseChangeNatTrans w₁).app F) := by
  let α := baseChangeNatTrans w₂
  let e := (pullbackId X).app F
  have : IsIso (α.app F) := H
  have hcomp : IsIso (α.app ((Scheme.Modules.pullback (𝟙 X)).obj F) ≫
      (Scheme.Modules.pullback g₂ ⋙ pushforward q₂).map e.hom) := by
    rw [← α.naturality e.hom]
    change IsIso ((pushforward π ⋙ Scheme.Modules.pullback j₂).map e.hom ≫ α.app F)
    infer_instance
  have H' : IsIso (α.app ((Scheme.Modules.pullback (𝟙 X)).obj F)) :=
    IsIso.of_isIso_comp_right _ ((Scheme.Modules.pullback g₂ ⋙ pushforward q₂).map e.hom)
  exact isIso_baseChangeNatTrans_of_cornerIso w₁ w₂ (b := 𝟙 X) (d := 𝟙 T) hq
    (by rw [Category.id_comp, Category.comp_id])
    ((Category.comp_id _).trans hg) ((Category.comp_id _).trans hj) F H'

/-- The base-change morphism of a Cartesian square over an open immersion is invertible. -/
theorem isIso_baseChangeHom_of_isOpenImmersion
    {X T Y S : Scheme.{u}} {π : X ⟶ T} {j : S ⟶ T} [IsOpenImmersion j]
    {ρ : Y ⟶ S} {u : Y ⟶ X} (hu : IsPullback u ρ π j) (F : X.Modules) :
    IsIso ((baseChangeNatTrans hu.w).app F) := by
  let W := j.opensRange
  let e := j.isoOpensRange
  have hje : e.hom ≫ W.ι = j := j.isoOpensRange_hom_ι
  have overImage : IsPullback u (ρ ≫ e.hom) π W.ι :=
    hu.of_iso (Iso.refl _) (Iso.refl _) e (Iso.refl _)
      (by simp only [Iso.refl_hom, Category.comp_id, Category.id_comp])
      (by simp only [Iso.refl_hom, Category.id_comp])
      (by simp only [Iso.refl_hom, Category.comp_id, Category.id_comp])
      (by rw [hje, Iso.refl_hom, Category.comp_id])
  let standard := IsPullback.of_hasPullback π W.ι
  exact isIso_baseChange_of_source_and_base_iso hu.w standard.w
    (IsPullback.isoIsPullback _ _ overImage standard) e
    (IsPullback.isoIsPullback_hom_fst _ _ overImage standard)
    (IsPullback.isoIsPullback_hom_snd _ _ overImage standard) hje F
    (isIso_baseChangeNatTrans_pullback π W F)

/-- Invertibility depends only on the Cartesian square up to isomorphism of its pullback. -/
theorem isIso_baseChangeHom_iff_of_isPullback
    {X T T' X₁ X₂ : Scheme.{u}} {π : X ⟶ T} {ψ : T' ⟶ T}
    {π₁ : X₁ ⟶ T'} {g₁ : X₁ ⟶ X} {π₂ : X₂ ⟶ T'} {g₂ : X₂ ⟶ X}
    (h₁ : IsPullback g₁ π₁ π ψ) (h₂ : IsPullback g₂ π₂ π ψ) (F : X.Modules) :
    IsIso ((baseChangeNatTrans h₁.w).app F) ↔ IsIso ((baseChangeNatTrans h₂.w).app F) := by
  have transfer {P Q : Scheme.{u}} {f : P ⟶ X} {g : Q ⟶ X}
      {p : P ⟶ T'} {q : Q ⟶ T'} (hf : IsPullback f p π ψ) (hg : IsPullback g q π ψ) :
      IsIso ((baseChangeNatTrans hg.w).app F) → IsIso ((baseChangeNatTrans hf.w).app F) :=
    isIso_baseChange_of_source_and_base_iso hf.w hg.w
      (IsPullback.isoIsPullback _ _ hf hg) (Iso.refl _)
      (IsPullback.isoIsPullback_hom_fst _ _ hf hg)
      (by rw [Iso.refl_hom, Category.comp_id]; exact IsPullback.isoIsPullback_hom_snd _ _ hf hg)
      (Category.id_comp _) F
  exact ⟨transfer h₂ h₁, transfer h₁ h₂⟩

/-- The base-change morphism is invertible if it is invertible on Cartesian
neighborhoods covering the new base. -/
theorem isIso_baseChangeHom_of_forall_exists_isPullback
    {X T X' T' : Scheme.{u}} {π : X ⟶ T} {ψ : T' ⟶ T} {π' : X' ⟶ T'} {g' : X' ⟶ X}
    (hcart : IsPullback g' π' π ψ) (F : X.Modules)
    (h : ∀ y : T', ∃ (W : T.Opens) (W' : T'.Opens) (_ : y ∈ W') (S S' Y Y' : Scheme.{u})
      (e : S ≅ W.toScheme) (e' : S' ≅ W'.toScheme) (φ : S' ⟶ S)
      (_ : (e'.hom ≫ W'.ι) ≫ ψ = φ ≫ e.hom ≫ W.ι)
      (ρ : Y ⟶ S) (i : Y ⟶ X) (_ : IsPullback i ρ π (e.hom ≫ W.ι))
      (ρ' : Y' ⟶ S') (v : Y' ⟶ Y) (hv : IsPullback v ρ' ρ φ),
      IsIso ((baseChangeNatTrans hv.w).app ((Scheme.Modules.pullback i).obj F))) :
    IsIso ((baseChangeNatTrans hcart.w).app F) := by
  choose W W' hy S S' Y Y' e e' φ heq ρ i hu ρ' v hv hiso using h
  have cover : IsOpenCover W' :=
    eq_top_iff.2 fun y _ => TopologicalSpace.Opens.mem_iSup.2 ⟨y, hy y⟩
  refine isIso_baseChangeNatTrans_of_cover hcart.w F W' cover fun y => ?_
  let sq := (isPullback_morphismRestrict π' (W' y)).flip.paste_horiz hcart
  let model := (hv y).paste_horiz (hu y)
  have ho : IsIso ((baseChangeNatTrans (hu y).w).app F) :=
    isIso_baseChangeHom_of_isOpenImmersion (hu y) F
  have hm : IsIso ((baseChangeNatTrans model.w).app F) :=
    isIso_baseChangeNatTrans_vcomp (hv y).w (hu y).w model.w F (Functor.map_isIso _ _) (hiso y)
  have localSquare : IsPullback (v y ≫ i y) (ρ' y ≫ (e' y).hom) π ((W' y).ι ≫ ψ) :=
    model.of_iso (Iso.refl _) (Iso.refl _) (e' y) (Iso.refl _)
      (by simp only [Iso.refl_hom, Category.comp_id, Category.id_comp])
      (by simp only [Iso.refl_hom, Category.id_comp])
      (by simp only [Iso.refl_hom, Category.comp_id, Category.id_comp])
      (by
        rw [Iso.refl_hom, Category.comp_id]
        exact (heq y).symm.trans (Category.assoc _ _ _))
  let θ := IsPullback.isoIsPullback _ _ sq localSquare
  have hθq : θ.hom ≫ ρ' y ≫ (e' y).hom = π' ∣_ W' y :=
    IsPullback.isoIsPullback_hom_snd _ _ sq localSquare
  have hq : θ.hom ≫ ρ' y = (π' ∣_ W' y) ≫ (e' y).inv := by
    apply (cancel_mono (e' y).hom).mp
    rw [Category.assoc, hθq, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have hj : (e' y).inv ≫ φ y ≫ (e y).hom ≫ (W y).ι = (W' y).ι ≫ ψ := by
    rw [← heq y, Category.assoc, Iso.inv_hom_id_assoc]
  exact isIso_baseChange_of_source_and_base_iso sq.w model.w θ (e' y).symm
    (IsPullback.isoIsPullback_hom_fst _ _ sq localSquare) hq hj F hm

end AlgebraicGeometry.Scheme.Modules

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.SectionZeroScheme
public import Nyll.SchemeTheory.Modules.Sections.IhomSections

/-! # The coefficient ideal as the image of the dual morphism -/

@[expose] public section

universe u

open CategoryTheory MonoidalCategory Opposite

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} {M : X.Modules} (s : 𝟙_ X.Modules ⟶ M)

private theorem transportUnit {U V : X.Opens} (e : V = U) (i : V ⟶ U)
    (m : Γ(𝟙_ X.Modules, U)) :
    (𝟙_ X.Modules).presheaf.map (eqToHom e.symm).op
      ((𝟙_ X.Modules).presheaf.map i.op m) = m := by
  subst V
  rw [Subsingleton.elim i (𝟙 U)]
  simp only [eqToHom_refl, op_id, CategoryTheory.Functor.map_id]
  rfl

theorem ofUnitSection_sectionDual_app (U : X.Opens) (t : Γ(Modules.tensorDual M, U)) :
    ofUnitSection U ((sectionDual s).app U t) =
      coeff s U (ihomSectionsEquiv M (𝟙_ X.Modules) U t ≫ (restrictUnitIso' U.ι).hom) := by
  let V := U.ι ''ᵁ ⊤
  let i : V ⟶ U := homOfLE (U.ι_image_le ⊤)
  let φ := ihomSectionsEquiv M (𝟙_ X.Modules) U t
  have eval : φ.app ⊤ (restrictSection s U) =
      (𝟙_ X.Modules).presheaf.map i.op ((sectionDual s).app U t) := by
    have nat := (NatTrans.naturality_apply (sectionDual s).mapPresheaf i.op t).symm
    refine Eq.trans ?_ nat.symm
    unfold φ
    erw [ihomSectionsEquiv_app_apply]
    change _ = (MonoidalClosed.unitIsoSelf (𝟙_ X.Modules)).hom.app V
      (((MonoidalClosed.pre s).app (𝟙_ X.Modules)).app V
        ((Modules.tensorDual M).presheaf.map i.op t))
    rw [unitIsoSelf_hom_app, ihomEval_pre_app]
    rfl
  change _ = X.presheaf.map (eqToHom U.ι_image_top.symm).op
    ((restrictUnitIso' U.ι).hom.app ⊤ (φ.app ⊤ (restrictSection s U)))
  rw [restrictUnitIso_ι_hom_app_apply, eval]
  exact congrArg (ofUnitSection U) (transportUnit U.ι_image_top i _).symm

theorem mem_coeffIdeal_iff_dual_image (U : X.Opens) (x : Γ(X, U)) :
    x ∈ coeffIdeal s U ↔ ∃ t : Γ(Modules.tensorDual M, U),
      ofUnitSection U ((sectionDual s).app U t) = x := by
  constructor
  · intro hx
    change x ∈ Submodule.span Γ(X, U) (Set.range (coeff s U)) at hx
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨φ, rfl⟩ := hy
      refine ⟨(ihomSectionsEquiv M (𝟙_ X.Modules) U).symm
        (φ ≫ (restrictUnitIso' U.ι).inv), ?_⟩
      rw [ofUnitSection_sectionDual_app, AddEquiv.apply_symm_apply, Category.assoc,
        Iso.inv_hom_id, Category.comp_id]
    | zero => exact ⟨0, by rw [map_zero]; rfl⟩
    | add a b _ _ ha hb =>
      obtain ⟨t, rfl⟩ := ha
      obtain ⟨u, rfl⟩ := hb
      exact ⟨t + u, by rw [map_add]; rfl⟩
    | smul a b _ hb =>
      obtain ⟨t, rfl⟩ := hb
      exact ⟨a • t, by rw [Hom.app_smul, ofUnitSection_smul, smul_eq_mul]⟩
  · rintro ⟨t, rfl⟩
    rw [ofUnitSection_sectionDual_app]
    exact coeff_mem_coeffIdeal _ _ _

end AlgebraicGeometry.Scheme.Modules

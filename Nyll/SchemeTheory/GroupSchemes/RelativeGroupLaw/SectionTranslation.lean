/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.GroupSchemes.RelativeGroupLaw.KernelPair

/-!
# Translating by a relative group section

The right translation is a scheme automorphism, and a section in the
kernel of a homomorphism gives an automorphism over the target group.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory NeronModelInfra

namespace GoodReductionJacobian.RelativeGroupLaw

universe u

variable {R : Type u} [CommRing R] {J : Scheme.{u}} {f : J ⟶ Spec (.of R)}
variable (G : RelativeGroupLaw R f) (u : SchemeHomOver (𝟙 (Spec (.of R))) f)

local infixl:80 " ⊚ " => NeronModelInfra.schemeHomOverComp

/-- Restrict a base section to the given test scheme. -/
def sectionPoint {X : Scheme.{u}} (t : X ⟶ Spec (.of R)) : SchemeHomOver t f :=
  ⟨t ≫ u.val, by rw [Category.assoc, u.property, Category.comp_id]⟩

/-- Right multiplication by the given section. -/
def sectionTranslation : SchemeHomOver f f := G.mul f idPoint (sectionPoint u f)

/-- The section translation at every test object is multiplication by the
original section evaluated at the test object. -/
theorem sectionTranslation_apply {X : Scheme.{u}} {t : X ⟶ Spec (.of R)}
    (x : SchemeHomOver t f) :
    x ⊚ G.sectionTranslation u = G.mul t x (sectionPoint u t) := by
  have h : x ⊚ sectionPoint u f = sectionPoint u t := by
    apply Subtype.ext
    change x.val ≫ f ≫ u.val = t ≫ u.val
    rw [← Category.assoc, x.property]
  rw [sectionTranslation, G.pointEval_mul, idPoint, schemeHomOverComp_id_right, h]

private theorem sectionTranslation_comp_eq_id (v : SchemeHomOver (𝟙 (Spec (.of R))) f)
    (h : G.mul (𝟙 _) u v = G.one (𝟙 _)) :
    (G.sectionTranslation u).val ≫ (G.sectionTranslation v).val = 𝟙 J := by
  have he : G.mul f (sectionPoint u f) (sectionPoint v f) = G.one f :=
    (G.mul_natural (𝟙 _) f f (Category.comp_id _) u v).symm.trans
      ((congrArg (fun p => schemeHomOverComp f (Category.comp_id _) p) h).trans
        (G.one_natural (𝟙 _) f f (Category.comp_id _)))
  have e := G.sectionTranslation_apply v (G.sectionTranslation u)
  rw [sectionTranslation, G.mul_assoc, he, G.mul_one] at e
  exact congrArg Subtype.val e

/-- A translation is an isomorphism even when the group is not commutative. -/
instance isIso_sectionTranslation : IsIso (G.sectionTranslation u).val :=
  ⟨⟨(G.sectionTranslation (G.inv (𝟙 _) u)).val,
    G.sectionTranslation_comp_eq_id u _ (G.mul_inv_cancel _ u),
    G.sectionTranslation_comp_eq_id _ u (G.inv_mul_cancel _ u)⟩⟩

/-- Translation by a section in the kernel preserves the entire morphism. -/
theorem sectionTranslation_comp_of_kernel {J' : Scheme.{u}} {f' : J' ⟶ Spec (.of R)}
    (G' : RelativeGroupLaw R f') (p : SchemeHomOver f f') (hp : G.IsHom G' p)
    (hu : u ⊚ p = G'.one (𝟙 _)) :
    (G.sectionTranslation u).val ≫ p.val = p.val := by
  have he : sectionPoint u f ⊚ p = G'.one f := by
    have h := congrArg (fun x => sectionPoint x f) hu
    have h' : sectionPoint (G'.one (𝟙 _)) f = G'.one f :=
      G'.one_natural (𝟙 _) f f (Category.comp_id _)
    apply Subtype.ext
    exact (Category.assoc f u.val p.val).trans (congrArg Subtype.val (h.trans h'))
  have h := hp f idPoint (sectionPoint u f)
  rw [he, G'.mul_one, idPoint, schemeHomOverComp_id_left] at h
  exact congrArg Subtype.val h

end GoodReductionJacobian.RelativeGroupLaw

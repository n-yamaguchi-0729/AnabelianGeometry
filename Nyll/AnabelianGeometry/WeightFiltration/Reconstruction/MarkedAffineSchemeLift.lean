/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.Algebra.Category.Ring.Basic

/-! # Lifting the actual affine residue isomorphism -/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace AnabelianGeometry.WeightFiltration

universe u

/-- An isomorphism of the actual affine algebras realizing the specified
residue ring equation lifts that same residue isomorphism of schemes. -/
theorem exists_affineSchemeIso_lifting_residue
    {R : Type u} [CommRing R] {U V Uₛ Vₛ : Scheme.{u}} [IsAffine U] [IsAffine V]
    (f : U ⟶ Spec (.of R)) (g : V ⟶ Spec (.of R))
    (a : Uₛ ⟶ U) (b : Vₛ ⟶ V) (Fₛ : Uₛ ≅ Vₛ) :
    let _ : Algebra R Γ(U, ⊤) :=
      (f.appTop.hom.comp (Scheme.ΓSpecIso (.of R)).inv.hom).toAlgebra
    let _ : Algebra R Γ(V, ⊤) :=
      (g.appTop.hom.comp (Scheme.ΓSpecIso (.of R)).inv.hom).toAlgebra
    ∀ E : Γ(V, ⊤) ≃ₐ[R] Γ(U, ⊤),
      a.appTop.hom.comp E.toRingHom = Fₛ.hom.appTop.hom.comp b.appTop.hom →
      ∃ F : U ≅ V, F.hom ≫ g = f ∧ Fₛ.hom ≫ b = a ≫ F.hom := by
  intro algU algV E hE
  let T := Scheme.Spec.mapIso E.toRingEquiv.toCommRingCatIso.op
  let F := U.isoSpec ≪≫ T ≪≫ V.isoSpec.symm
  have hProj : F.hom ≫ V.isoSpec.hom =
      U.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom E.toRingHom) := by
    change (U.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom E.toRingHom) ≫
      V.isoSpec.inv) ≫ V.isoSpec.hom = _
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have hf : F.hom.appTop = CommRingCat.ofHom E.toRingHom := by
    apply Spec.map_injective
    apply (cancel_epi U.isoSpec.hom).mp
    exact (Scheme.isoSpec_hom_naturality F.hom).trans hProj
  refine ⟨F, ?_, ?_⟩
  · apply ext_of_isAffine
    apply (cancel_epi (Scheme.ΓSpecIso (.of R)).inv).mp
    rw [Scheme.Hom.comp_appTop, hf]
    apply CommRingCat.hom_ext
    apply RingHom.ext
    exact E.commutes
  · apply ext_of_isAffine
    rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop, hf]
    exact CommRingCat.hom_ext hE.symm

end AnabelianGeometry.WeightFiltration

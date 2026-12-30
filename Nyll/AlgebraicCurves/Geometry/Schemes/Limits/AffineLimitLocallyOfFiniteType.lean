/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import Mathlib.AlgebraicGeometry.Morphisms.Immersion

/-!
# Detecting local finite type by descent of affine points

An affine open chart factors through the spectrum of a finitely generated
subalgebra by hypothesis. Its first leg is an immersion by cancellation, so
both legs of the resulting map to the base are locally of finite type.
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.AffineLimit

theorem locallyOfFiniteType_of_forall_exists_fg_factor {R :
    Type u} [CommRing R] {X : Scheme.{u}}
    (ξ : X ⟶ Spec (CommRingCat.of R))
    (h : ∀ (A : Type u) [CommRing A] [Algebra R A] (φ : Spec (CommRingCat.of A) ⟶ X),
      φ ≫ ξ = Spec.map (CommRingCat.ofHom (algebraMap R A)) →
      ∃ (A₀ : Subalgebra R A) (_ : A₀.FG) (φ₀ : Spec (CommRingCat.of ↥A₀) ⟶ X),
        φ₀ ≫ ξ = Spec.map (CommRingCat.ofHom (algebraMap R ↥A₀)) ∧
        Spec.map (CommRingCat.ofHom A₀.val.toRingHom) ≫ φ₀ = φ) :
    LocallyOfFiniteType ξ := by
  have chart (B : CommRingCat.{u}) (j : Spec B ⟶ X) [IsOpenImmersion j] :
      LocallyOfFiniteType (j ≫ ξ) := by
    let : Algebra R B := (Spec.preimage (j ≫ ξ)).hom.toAlgebra
    have over : j ≫ ξ = Spec.map (CommRingCat.ofHom (algebraMap R B)) :=
      (Spec.map_preimage (j ≫ ξ)).symm
    obtain ⟨C, fg, a, base, eq⟩ := h B j over
    let b := Spec.map (CommRingCat.ofHom C.val.toRingHom)
    have : IsImmersion (b ≫ a) := by
      change IsImmersion (Spec.map (CommRingCat.ofHom C.val.toRingHom) ≫ a)
      rw [eq]
      infer_instance
    have : IsImmersion b := IsImmersion.of_comp b a
    have : LocallyOfFiniteType (a ≫ ξ) := by
      rw [base, HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType), CommRingCat.hom_ofHom]
      exact RingHom.finiteType_algebraMap.mpr ((Subalgebra.fg_iff_finiteType C).mp fg)
    rw [← eq, Category.assoc]
    exact inferInstanceAs (LocallyOfFiniteType (b ≫ a ≫ ξ))
  rw [HasRingHomProperty.iff_of_source_openCover (P := @LocallyOfFiniteType) X.affineCover]
  intro i
  exact (HasRingHomProperty.iff_of_isAffine (P := @LocallyOfFiniteType)
    (f := X.affineCover.f i ≫ ξ)).mp (@chart _ (X.affineCover.f i) (X.affineCover.map_prop i))

end AlgebraicGeometry.AffineLimit

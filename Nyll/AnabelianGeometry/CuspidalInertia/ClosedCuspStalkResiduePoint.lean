/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.CuspidalInertia.ClosedCuspResidueLocalization

/-! # Closed-cusp residue labels from fixed geometric points -/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory SchemeTheory EtaleFundamentalGroups.Inertia

namespace AlgebraicGeometry.Scheme

universe u

/-- A coefficient automorphism fixing a lifted point over the original
scheme fixes every original local coefficient evaluated at that point. -/
theorem fixed_stalkClosedPointTo_comp_of_fixed_point
    {κ : Type u} [Field κ] {C Z : Scheme.{u}} (f : Z ⟶ C)
    (x : Spec (.of κ) ⟶ Z) (θ : Z ≅ Z) (σ : κ ≃+* κ)
    (hθ : θ.hom ≫ f = f)
    (hx : x ≫ θ.hom = Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ x)
    (a : C.presheaf.stalk (f (x (IsLocalRing.closedPoint κ)))) :
    σ ((stalkClosedPointTo x).hom ((f.stalkMap (x (IsLocalRing.closedPoint κ))).hom a)) =
      (stalkClosedPointTo x).hom ((f.stalkMap (x (IsLocalRing.closedPoint κ))).hom a) := by
  let z := x (IsLocalRing.closedPoint κ)
  let y := f z
  let ρ : C.presheaf.stalk y ⟶ CommRingCat.of κ := f.stalkMap z ≫ stalkClosedPointTo x
  let σS := Spec.map (CommRingCat.ofHom σ.toRingHom)
  have hproj : x ≫ f = σS ≫ (x ≫ f) := by
    calc
      x ≫ f = x ≫ θ.hom ≫ f := congrArg (fun g => x ≫ g) hθ.symm
      _ = (x ≫ θ.hom) ≫ f := (Category.assoc _ _ _).symm
      _ = (σS ≫ x) ≫ f := congrArg (fun g => g ≫ f) hx
      _ = σS ≫ (x ≫ f) := Category.assoc _ _ _
  have hρ : Spec.map ρ ≫ C.fromSpecStalk y = x ≫ f := by
    change Spec.map (f.stalkMap z ≫ stalkClosedPointTo x) ≫ C.fromSpecStalk y = _
    rw [Spec.map_comp, Category.assoc, SpecMap_stalkMap_fromSpecStalk,
      ← Category.assoc, Spec_stalkClosedPointTo_fromSpecStalk]
  have hσρ : Spec.map ρ = σS ≫ Spec.map ρ := by
    apply (cancel_mono (C.fromSpecStalk y)).mp
    rw [Category.assoc, hρ]
    exact hproj
  change Spec.map ρ = Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ Spec.map ρ at hσρ
  rw [← Spec.map_comp] at hσρ
  exact (congrArg (fun g : C.presheaf.stalk y ⟶ CommRingCat.of κ => g.hom a)
    (Spec.map_injective hσρ)).symm

end AlgebraicGeometry.Scheme

namespace AnabelianGeometry.CuspidalInertia

universe u

/-- For the same normalization prime, the residue embedding of the original
closed cusp is fixed whenever the actual point over it is fixed. The local
coefficient compatibility identifies the maps with the two scheme stalks. -/
theorem closedCuspResidueMap_fixed_of_geometricPoint
    (k A B R κ Ω : Type u)
    [Field k] [CommRing A] [CommRing B] [CommRing R] [IsLocalRing R] [Field κ] [Field Ω]
    [Algebra k A] [Algebra k κ] [Algebra k Ω] [Algebra A Ω] [Algebra κ Ω]
    [Algebra A B] [Algebra.IsIntegral A B] [Algebra B R] [Algebra B Ω] [Algebra R Ω]
    [IsScalarTower k A Ω] [IsScalarTower k κ Ω] [IsScalarTower A B Ω] [IsScalarTower B R Ω]
    [Algebra κ R] [IsScalarTower κ R Ω] [Algebra.IsAlgebraic k κ] [IsAlgClosed κ]
    (Q : Ideal (normalizationCommAlgCat A Ω)) [Q.IsMaximal]
    [Algebra.IsAlgebraic k (A ⧸ Q.under A)]
    (q : Ideal (normalizationCommAlgCat R Ω)) [q.IsMaximal]
    (hQ : q.comap (normalizationIntegralLocalizedBaseRingMap A B R Ω) = Q)
    (r : R →ₐ[κ] κ) (hr : RingHom.ker r.toRingHom = IsLocalRing.maximalIdeal R)
    {C Z : Scheme.{u}} (f : Z ⟶ C) (x : Spec (.of κ) ⟶ Z)
    (α : A →+* C.presheaf.stalk (f (x (IsLocalRing.closedPoint κ))))
    (β : R →+* Z.presheaf.stalk (x (IsLocalRing.closedPoint κ)))
    (hr' : ∀ b : R, r b = (Scheme.stalkClosedPointTo x).hom (β b))
    (hcoef : ∀ a : A, β (algebraMap B R (algebraMap A B a)) =
      (f.stalkMap (x (IsLocalRing.closedPoint κ))).hom (α a))
    (θ : Z ≅ Z) (σ : κ ≃+* κ) (hθ : θ.hom ≫ f = f)
    (hx : x ≫ θ.hom = Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ x) :
    ∀ a : A, σ (closedCuspResidueMap k A κ Ω Q a) = closedCuspResidueMap k A κ Ω Q a := by
  intro a
  rw [closedCuspResidueMap_eq_localized_geometric_residue k A B R κ Ω Q q hQ r hr,
    hr', hcoef]
  exact Scheme.fixed_stalkClosedPointTo_comp_of_fixed_point f x θ σ hθ hx (α a)

end AnabelianGeometry.CuspidalInertia

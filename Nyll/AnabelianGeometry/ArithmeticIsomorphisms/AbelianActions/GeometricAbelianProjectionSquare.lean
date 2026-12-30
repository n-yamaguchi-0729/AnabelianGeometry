/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.GrothendieckConjecture.MStep.NumberField.MixedQuotient.PuncturedCurves.GeometricAbelianCoefficientAction
public import Nyll.EtaleFundamentalGroups.GeometricFiber.RelativeGenericFundamentalGroupSquare

/-! # Projection squares for full geometric abelianizations -/

public section

noncomputable section

open CategoryTheory CategoryTheory.PreGaloisCategory
open AlgebraicGeometry AlgebraicGeometry.FiniteEtale ProCGroups.Abelian

namespace AnabelianGeometry.ArithmeticIsomorphisms

/-- Passing to full geometric abelianizations makes a commuting scheme
square commute for every choice of the four geometric paths. -/
theorem geometricAbelianMap_commuting_square
    {U V X Y : Scheme} (a : U ⟶ X) (b : V ⟶ Y)
    (f : U ⟶ V) (F : X ⟶ Y) (hF : a ≫ F = f ≫ b)
    {Ω Λ Ξ Θ : Type} [Field Ω] [Field Λ] [Field Ξ] [Field Θ]
    (x : Spec (.of Ω) ⟶ U) (y : Spec (.of Λ) ⟶ V)
    (z : Spec (.of Ξ) ⟶ X) (w : Spec (.of Θ) ⟶ Y)
    (s : fiber (x ≫ a) ≅ fiber z) (t : fiber (y ≫ b) ≅ fiber w)
    (u : fiber (x ≫ f) ≅ fiber y) (v : fiber (z ≫ F) ≅ fiber w) :
    ∀ c, geometricAbelianMap y w b t (geometricAbelianMap x y f u c) =
      geometricAbelianMap z w F v (geometricAbelianMap x z a s c) := by
  obtain ⟨c, hc⟩ := exists_relativeGenericFundamentalGroupSquare_up_to_inner
    a b f F hF x y z w s t u v
  intro q
  obtain ⟨g, rfl⟩ := TopologicalAbelianization.surjective_mk (Aut (fiber x)) q
  let m := TopologicalAbelianization.mk (Aut (fiber w))
  change m (t.conjAut (fundamentalGroupHom b y (u.conjAut (fundamentalGroupHom f x g)))) =
    m (v.conjAut (fundamentalGroupHom F z (s.conjAut (fundamentalGroupHom a x g))))
  rw [hc, map_mul, map_mul, map_inv, mul_comm (m c), mul_assoc, mul_inv_cancel, mul_one]

/-- The comparison modulo the chosen exponent descends through the actual
coefficient projection to the original geometric abelianizations. -/
theorem geometricAbelianMap_modPowers_of_projectionSquare
    {U V X Y : Scheme} (a : U ⟶ X) (b : V ⟶ Y)
    (f : U ⟶ V) (F : X ⟶ Y) (hF : a ≫ F = f ≫ b)
    {Ω Λ Ξ Θ : Type} [Field Ω] [Field Λ] [Field Ξ] [Field Θ]
    (x : Spec (.of Ω) ⟶ U) (y : Spec (.of Λ) ⟶ V)
    (z : Spec (.of Ξ) ⟶ X) (w : Spec (.of Θ) ⟶ Y)
    (s : fiber (x ≫ a) ≅ fiber z) (t : fiber (y ≫ b) ≅ fiber w)
    (u : fiber (x ≫ f) ≅ fiber y) (v : fiber (z ≫ F) ≅ fiber w)
    (N : ℕ)
    (E : TopologicalAbelianization (Aut (fiber y)) ≃ₜ*
      TopologicalAbelianization (Aut (fiber w)))
    (hE : ∀ q, E q = geometricAbelianMap y w b t q)
    (hSurj : Function.Surjective (geometricAbelianMap x z a s))
    (Φ : TopologicalAbelianization (Aut (fiber z)) ≃ₜ*
      TopologicalAbelianization (Aut (fiber w))) :
    let P := (powMonoidHom (α := TopologicalAbelianization (Aut (fiber y))) N).range
    let Q := (powMonoidHom (α := TopologicalAbelianization (Aut (fiber w))) N).range
    (∀ q, QuotientGroup.mk' P (geometricAbelianMap x y f u q) =
      QuotientGroup.mk' P (E.symm (Φ (geometricAbelianMap x z a s q)))) →
    ∀ q, QuotientGroup.mk' Q (geometricAbelianMap z w F v q) = QuotientGroup.mk' Q (Φ q) := by
  intro P Q h q
  obtain ⟨r, rfl⟩ := hSurj q
  have hPQ : P ≤ Q.comap E.toMulEquiv.toMonoidHom := by
    rintro _ ⟨c, rfl⟩
    exact ⟨E c, (map_pow E c N).symm⟩
  let Qe := QuotientGroup.map P Q E.toMulEquiv.toMonoidHom hPQ
  have hEq := congrArg Qe (h r)
  change QuotientGroup.mk' Q (E (geometricAbelianMap x y f u r)) =
    QuotientGroup.mk' Q (E (E.symm (Φ (geometricAbelianMap x z a s r)))) at hEq
  rw [hE, E.apply_symm_apply, geometricAbelianMap_commuting_square a b f F hF x y z w s t u v]
    at hEq
  exact hEq

end AnabelianGeometry.ArithmeticIsomorphisms

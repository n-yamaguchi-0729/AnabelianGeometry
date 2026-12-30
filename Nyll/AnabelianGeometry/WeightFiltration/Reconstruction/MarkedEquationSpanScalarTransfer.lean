/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.MarkedAffineEquationsScalarMap

/-! # Normalized equation spans after scalar transfer -/

@[expose] public section

noncomputable section

open MvPolynomial

namespace AnabelianGeometry.WeightFiltration

universe u

private theorem coefficient_mem_span_of_mappedEquations
    {R S K A B C E E' V L : Type u} [CommRing R] [CommRing S] [Field K]
    [CommRing A] [CommRing B] [CommRing C]
    [Algebra R A] [Algebra R B] [Algebra R C] [Algebra S C] [Algebra K C]
    [Algebra S B] [Algebra R S] [IsScalarTower R S C]
    (q : A →ₐ[R] B) (f : B →ₐ[S] C)
    (equations : E → MvPolynomial V A) (equations' : E' → MvPolynomial V B)
    (j : E → E') (hj : Function.Surjective j)
    (hMap : ∀ e, MvPolynomial.map q.toRingHom (equations e) = equations' (j e))
    (basis : L → C)
    (hSpan : ∀ e d, f (q ((equations e).coeff d)) ∈ Submodule.span K (Set.range basis)) :
    ∀ e' d, f ((equations' e').coeff d) ∈ Submodule.span K (Set.range basis) := by
  intro e' d
  obtain ⟨e, rfl⟩ := hj e'
  rw [← hMap e, MvPolynomial.coeff_map]
  exact hSpan e d

/-- The generic high-pole bound for the original first-chart equations
also bounds the actual equations after enlarging their coefficients. -/
theorem firstMarkedEquation_genericSpan_of_scalarMap
    {R S K A B C I J L : Type u} [CommRing R] [CommRing S] [Field K]
    [CommRing A] [CommRing B] [CommRing C]
    [Algebra R S] [Algebra R A] [Algebra R B] [Algebra S B] [IsScalarTower R S B]
    [Algebra R C] [Algebra S C] [IsScalarTower R S C] [Algebra K C]
    [Fintype I] [Fintype J] [DecidableEq (MvPolynomial J S)]
    (q : A →ₐ[R] B) (f : B →ₐ[S] C) (a : I → A) (rb : Finset (MvPolynomial J R))
    (basis : L → C)
    (hSpan : ∀ e d, f (q ((markedIsomFirstAlgebraEquation a rb e).coeff d)) ∈
      Submodule.span K (Set.range basis)) :
    ∀ e d, f ((markedIsomFirstAlgebraEquation (R := S) (q ∘ a)
      (rb.image (MvPolynomial.map (algebraMap R S))) e).coeff d) ∈
        Submodule.span K (Set.range basis) :=
  coefficient_mem_span_of_mappedEquations q f (markedIsomFirstAlgebraEquation a rb)
    (markedIsomFirstAlgebraEquation (q ∘ a) (rb.image (MvPolynomial.map (algebraMap R S))))
    (Sum.map (markedRelationIndexScalarMap (S := S) rb) (id : I → I))
    ((markedRelationIndexScalarMap_surjective (S := S) rb).sumMap Function.surjective_id)
    (map_markedIsomFirstAlgebraEquation q a rb) basis hSpan

/-- The same coefficient extension for the actual second-chart equations. -/
theorem secondMarkedEquation_genericSpan_of_scalarMap
    {R S K A B C I J L : Type u} [CommRing R] [CommRing S] [Field K]
    [CommRing A] [CommRing B] [CommRing C]
    [Algebra R S] [Algebra R A] [Algebra R B] [Algebra S B] [IsScalarTower R S B]
    [Algebra R C] [Algebra S C] [IsScalarTower R S C] [Algebra K C]
    [Fintype I] [Fintype J] [DecidableEq (MvPolynomial I S)]
    (q : A →ₐ[R] B) (f : B →ₐ[S] C) (b : J → A) (ra : Finset (MvPolynomial I R))
    (basis : L → C)
    (hSpan : ∀ e d, f (q ((markedIsomSecondAlgebraEquation b ra e).coeff d)) ∈
      Submodule.span K (Set.range basis)) :
    ∀ e d, f ((markedIsomSecondAlgebraEquation (R := S) (q ∘ b)
      (ra.image (MvPolynomial.map (algebraMap R S))) e).coeff d) ∈
        Submodule.span K (Set.range basis) :=
  coefficient_mem_span_of_mappedEquations q f (markedIsomSecondAlgebraEquation b ra)
    (markedIsomSecondAlgebraEquation (q ∘ b) (ra.image (MvPolynomial.map (algebraMap R S))))
    (Sum.map (markedRelationIndexScalarMap (S := S) ra) (id : J → J))
    ((markedRelationIndexScalarMap_surjective (S := S) ra).sumMap Function.surjective_id)
    (map_markedIsomSecondAlgebraEquation q b ra) basis hSpan

end AnabelianGeometry.WeightFiltration

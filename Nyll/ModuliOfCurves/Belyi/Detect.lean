/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ModuliOfCurves.Belyi.FiniteEtale
public import Nyll.ModuliOfCurves.Belyi.Rigidity
public import Nyll.ModuliOfCurves.Belyi.Line
public import Nyll.ModuliOfCurves.Belyi.Lift

/-!
# Detecting a coefficient endomorphism on finite étale covers
-/

@[expose] public noncomputable section

namespace Nyll.ModuliOfCurves.Belyi

open Polynomial CategoryTheory AlgebraicGeometry

universe u

variable {K : Type u} [Field K] [CharZero K] [IsAlgClosed K]

/-- The polynomial cover as an object of the actual finite étale category. -/
def cover (p : K[X]) (hp : IsBelyiPolynomial p) : FiniteEtale (Spec (.of (Base K))) := by
  have := finiteEtale_over hp
  exact FiniteEtale.mk (Spec.map (CommRingCat.ofHom (over p)))

/-- A polynomial substitution gives an arrow of covers over the punctured line. -/
def coverMap (p : K[X]) (hp : IsBelyiPolynomial p) (q : K[X])
    (hq : IsBelyiPolynomial (p.comp q)) : cover _ hq ⟶ cover p hp :=
  MorphismProperty.Over.homMk (Spec.map (CommRingCat.ofHom (substitute p q))) (by
    change _ ≫ Spec.map (CommRingCat.ofHom (over p)) =
      Spec.map (CommRingCat.ofHom (over (p.comp q)))
    rw [← Spec.map_comp]
    exact congrArg Spec.map (congrArg CommRingCat.ofHom (substitute_over p q)))

private theorem ring_square {A B : Type u} [CommRing A] [CommRing B]
    (u : A →+* B) (f : Spec (.of A) ⟶ Spec (.of A)) (g : Spec (.of B) ⟶ Spec (.of B))
    (h : g ≫ Spec.map (CommRingCat.ofHom u) = Spec.map (CommRingCat.ofHom u) ≫ f) :
    (Spec.preimage g).hom.comp u = u.comp (Spec.preimage f).hom := by
  have he := congrArg Spec.preimage h
  rw [Spec.preimage_comp, Spec.preimage_comp, Spec.preimage_map] at he
  exact congrArg CommRingCat.Hom.hom he

/-- A compatible lifting to all finite étale covers of the punctured
line determines the coefficient action on an algebraic closure of ℚ. -/
theorem fixed_of_natural_scheme_lifts [Algebra.IsAlgebraic ℚ K] (σ : K →+* K)
    (h : HasNaturalLifts (Spec.map (CommRingCat.ofHom (onBase σ)))) (a : K) : σ a = a := by
  obtain ⟨Φ, hΦ, hn⟩ := h
  let φ (p : K[X]) (hp : IsBelyiPolynomial p) : Spec (.of (Coords p)) ⟶ Spec (.of (Coords p)) :=
    Φ (cover p hp)
  let f (p : K[X]) (hp : IsBelyiPolynomial p) := (Spec.preimage (φ p hp)).hom
  have hf (p : K[X]) (hp : IsBelyiPolynomial p) :
      (f p hp).comp (over p) = (over p).comp (onBase σ) := by
    have he := ring_square (over p) (Spec.map (CommRingCat.ofHom (onBase σ))) (φ p hp)
      (hΦ (cover p hp))
    rw [Spec.preimage_map] at he
    exact he
  refine fixed_of_natural_lifts σ f ?_ ?_ ?_ a
  · intro p hp b
    have he := DFunLike.congr_fun (hf p hp) (constants X b)
    rwa [RingHom.comp_apply, RingHom.comp_apply, over_constants, onBase_constants,
      over_constants] at he
  · intro p hp
    have he := DFunLike.congr_fun (hf p hp) (variableX X)
    rwa [RingHom.comp_apply, RingHom.comp_apply, over_X, onBase_X, over_X] at he
  · intro p hp q hq
    exact ring_square (substitute p q) (φ p hp) (φ _ hq)
      (hn _ _ (coverMap p hp q hq))

end Nyll.ModuliOfCurves.Belyi

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.HilbertianFields.Specialization.Existence
public import Nyll.GaloisCohomology.HilbertianFields.Specialization.Filter

/-!
# Equivalent criteria for Hilbertianity

The tests by Hilbert points and by avoiding rational roots are both
equivalent to the simultaneous preservation of separable irreducibilities.
-/

@[expose] public section

namespace HilbertianFields

open Filter Polynomial IntermediateField

universe u v

variable {K : Type u} [Field K] {I ι : Type*} {D : Ultrafilter I}

/-- Hilbert points in suitable ultrapowers suffice to prove Hilbertianity. -/
theorem isHilbertian_of_exists_hilbertPoint
    (h : ∀ (σ : Type) [Finite σ], ∃ (J : Type v) (U : Ultrafilter J) (x : J → σ → K),
      IsHilbertPoint K (germTuple U x)) : IsHilbertian K := by
  intro σ hσ s q hq hs
  obtain ⟨_, _, x, hx⟩ := h σ
  obtain ⟨j, hj⟩ := (hx.eventually_mem_hilbertSet s q hq hs).exists
  exact ⟨x j, hj⟩

/-- The independent tuple of coordinate functions can serve as the generic point. -/
theorem isHilbertian_iff_exists_hilbertPoint :
    IsHilbertian K ↔ ∀ (σ : Type) [Finite σ], ∃ U : Ultrafilter (σ → K),
      IsHilbertPoint K (germTuple U id) := by
  refine ⟨fun h => h.exists_hilbertPoint, fun h => ?_⟩
  apply isHilbertian_of_exists_hilbertPoint.{u, u}
  intro σ hσ
  obtain ⟨U, hU⟩ := h σ
  exact ⟨_, U, id, hU⟩

/-- At a Hilbert point a separable polynomial with no rational-function root
has no root in the ambient field. -/
theorem IsHilbertPoint.eval₂_ne_zero {E : Type*} [Field E] [Algebra K E] {x : ι → E}
    (hx : IsHilbertPoint K x) {p : Polynomial (MvPolynomial ι K)}
    (hs : (p.map (algebraMap _ (FractionRing (MvPolynomial ι K)))).Separable)
    (h : ∀ r : FractionRing (MvPolynomial ι K), aeval r p ≠ 0) (b : E) :
    eval₂ (MvPolynomial.aeval x).toRingHom b p ≠ 0 := by
  let A := adjoin K (Set.range x)
  let e := hx.independent.aevalEquivField.toRingEquiv
  let g := (algebraMap A E).comp e.toRingHom
  have he : (MvPolynomial.aeval x (R := K)).toRingHom =
      g.comp (algebraMap _ (FractionRing (MvPolynomial ι K))) :=
    RingHom.ext fun a => (hx.independent.aevalEquivField_algebraMap_apply_coe a).symm
  rw [he, ← eval₂_map]
  intro hb
  have hb' := hb
  rw [show g = (algebraMap A E).comp e.toRingHom from rfl, ← eval₂_map, ← aeval_def] at hb'
  have hm : b ∈ A := hx.mem b (hs.map.of_dvd (minpoly.dvd A b hb'))
  obtain ⟨r, hr⟩ := e.surjective (⟨b, hm⟩ : A)
  have hr' : g r = b := congrArg (algebraMap A E) hr
  rw [← hr', eval₂_at_apply, eval_map_algebraMap] at hb
  exact h r ((map_eq_zero_iff g g.injective).mp hb)

/-- The no-root form of Hilbert irreducibility with an exceptional hypersurface. -/
theorem IsHilbertian.exists_eval_no_root (hK : IsHilbertian K) {σ : Type} [Finite σ]
    (p : Polynomial (MvPolynomial σ K)) (q : MvPolynomial σ K) (hq : q ≠ 0)
    (hs : (p.map (algebraMap _ (FractionRing (MvPolynomial σ K)))).Separable)
    (h : ∀ r : FractionRing (MvPolynomial σ K), aeval r p ≠ 0) :
    ∃ a : σ → K, MvPolynomial.eval a q ≠ 0 ∧ ∀ b : K, eval₂ (MvPolynomial.eval a) b p ≠ 0 := by
  obtain ⟨U, hx⟩ := hK.exists_hilbertPoint σ
  have hq' := (algebraicIndependent_germTuple_iff U id).mp hx.independent q hq
  by_contra! hn
  choose! b hb using hn
  apply hx.eval₂_ne_zero hs h (Germ.coeRingHom U.toFilter b)
  rw [eval₂_germTuple]
  exact Germ.coe_eq.mpr (hq'.mono fun j hj => hb j hj)

/-- The single-equation criterion, allowing reducible separable equations. -/
theorem isHilbertian_iff_no_root :
    IsHilbertian K ↔ ∀ (σ : Type) [Finite σ] (p : Polynomial (MvPolynomial σ K))
      (q : MvPolynomial σ K), q ≠ 0 →
      (p.map (algebraMap _ (FractionRing (MvPolynomial σ K)))).Separable →
      (∀ r : FractionRing (MvPolynomial σ K), aeval r p ≠ 0) →
      ∃ a : σ → K, MvPolynomial.eval a q ≠ 0 ∧ ∀ b : K, eval₂ (MvPolynomial.eval a) b p ≠ 0 :=
  ⟨fun h _ _ => h.exists_eval_no_root,
    fun h => isHilbertian_iff_exists_hilbertPoint.mpr fun σ _ =>
      exists_hilbertPoint_of_no_root id (h σ)⟩

end HilbertianFields

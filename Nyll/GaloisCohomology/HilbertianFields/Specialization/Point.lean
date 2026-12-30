/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.HilbertianFields.Basic
public import Nyll.GaloisCohomology.HilbertianFields.Specialization.Descent
public import Nyll.GaloisCohomology.HilbertianFields.Specialization.Ultrapower

/-!
# Hilbert points

A Hilbert point is an algebraically independent tuple for which the rational
function field in the tuple is relatively separably closed in the ambient
field. In an ultrapower this is precisely what preserves every separable
irreducibility condition.
-/

@[expose] public section

namespace HilbertianFields

open Polynomial IntermediateField

variable (K : Type*) [Field K] {E : Type*} [Field E] [Algebra K E] {ι : Type*}

/-- A generic point of affine space preserving all separable irreducibilities. -/
structure IsHilbertPoint (x : ι → E) : Prop where
  /-- The coordinates are algebraically independent over the constant field. -/
  independent : AlgebraicIndependent K x
  /-- Every separably algebraic element over the rational function field is rational. -/
  mem : ∀ b : E, IsSeparable (adjoin K (Set.range x)) b → b ∈ adjoin K (Set.range x)

variable {K} {x : ι → E}

/-- Irreducible polynomials stay irreducible at a Hilbert point. -/
theorem IsHilbertPoint.irreducible (hx : IsHilbertPoint K x)
    {p : Polynomial (MvPolynomial ι K)}
    (hi : Irreducible (p.map (algebraMap _ (FractionRing (MvPolynomial ι K)))))
    (hs : (p.map (algebraMap _ (FractionRing (MvPolynomial ι K)))).Separable) :
    Irreducible (p.map (MvPolynomial.aeval x).toRingHom) := by
  let e := hx.independent.aevalEquivField.toRingEquiv
  let A := adjoin K (Set.range x)
  have he : (MvPolynomial.aeval x (R := K)).toRingHom =
      (algebraMap A E).comp (e.toRingHom.comp (algebraMap _ (FractionRing (MvPolynomial ι K)))) :=
    RingHom.ext fun a => (hx.independent.aevalEquivField_algebraMap_apply_coe a).symm
  rw [he, ← Polynomial.map_map, ← Polynomial.map_map]
  exact irreducible_map_of_separableClosure
    (fun b hb => ⟨⟨b, hx.mem b hb⟩, rfl⟩)
    ((MulEquiv.irreducible_iff (Polynomial.mapEquiv e)).mpr hi) hs.map

end HilbertianFields

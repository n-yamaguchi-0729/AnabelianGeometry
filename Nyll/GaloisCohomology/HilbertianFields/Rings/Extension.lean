/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.HilbertianFields.Rings.Basic
public import Nyll.GaloisCohomology.HilbertianFields.Inseparable.FiniteType

/-!
# Changing the coefficient field while keeping integral parameters

Finite generation and finite separable degree allow the same subring to
supply the parameters. In particular every separable Hilbert set in the
larger field contains a separable Hilbert set of the original field.
-/

@[expose] public section

namespace HilbertianFields

open Filter

variable {R K L : Type*} [CommRing R] [Field K] [Field L]
  [Algebra R K] [Algebra R L] [Algebra K L] [IsScalarTower R K L]

/-- Descent of separable Hilbert sets along algebraic extensions of
finite separable degree (Fried–Jarden, Proposition 13.3.3). -/
theorem tendsto_hilbertFilter_of_finite_sepDegree [Algebra.IsAlgebraic K L]
    (h : Field.sepDegree K L < Cardinal.aleph0) (ι : Type*) :
    Tendsto (fun a => algebraMap K L ∘ a) (hilbertFilter K ι) (hilbertFilter L ι) :=
  (tendsto_hilbertFilter_iff _).mpr fun _ hx => hx.finite_sepDegree L h

/-- The analogous inclusion for finitely generated extensions over an
infinite field holds even with transcendental generators. -/
theorem tendsto_hilbertFilter_of_finiteType [Infinite K] [Algebra.EssFiniteType K L]
    (ι : Type*) :
    Tendsto (fun a => algebraMap K L ∘ a) (hilbertFilter K ι) (hilbertFilter L ι) :=
  (tendsto_hilbertFilter_iff _).mpr fun _ hx => hx.finiteType L

/-- Integral specializations persist after adjoining finitely many
field generators to the coefficient field. -/
theorem IsHilbertianOver.finiteType (h : IsHilbertianOver R K)
    [Algebra.EssFiniteType K L] : IsHilbertianOver R L := by
  have : Infinite K := h.isHilbertian.infinite
  exact h.of_tendsto fun ι _ => tendsto_hilbertFilter_of_finiteType ι

/-- The parameter ring can also be kept after an arbitrary purely
inseparable extension of a finite separable extension. -/
theorem IsHilbertianOver.finite_sepDegree (h : IsHilbertianOver R K)
    [Algebra.IsAlgebraic K L] (hd : Field.sepDegree K L < Cardinal.aleph0) :
    IsHilbertianOver R L :=
  h.of_tendsto fun ι _ => tendsto_hilbertFilter_of_finite_sepDegree hd ι

end HilbertianFields

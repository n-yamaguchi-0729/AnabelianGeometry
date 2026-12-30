/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.MatchedOpen
public import Nyll.NeukirchUchida.ConjugateSquare

/-! # Residual conjugation on pairs of matched levels -/

public section

namespace Nyll.NeukirchUchida.GaloisLevel

open IntermediateField

variable {K L A B : Type*} [Field K] [Field L] [Field A] [Field B]
    [Algebra K A] [Algebra L B] [IsGalois K A] [IsGalois L B]
    {φ : Gal(A/K) ≃ₜ* Gal(B/L)}
    {D : FiniteGaloisIntermediateField K A} {C : FiniteGaloisIntermediateField L B}

/-- Conjugation on a normal open subgroup agrees with passage to the
matched extension. -/
theorem Matches.openEquiv_conjugation (m : Matches φ D C) (s : Gal(A/K))
    (g : Gal(A/D)) :
    m.openEquiv (conjugation (s.restrictNormal D).toRingEquiv s.toRingEquiv
        (fun x ↦ (s.restrictNormal_commutes D x).symm) g) =
      conjugation ((φ s).restrictNormal C).toRingEquiv (φ s).toRingEquiv
        (fun x ↦ ((φ s).restrictNormal_commutes C x).symm) (m.openEquiv g) := by
  apply AlgEquiv.ext
  intro x
  change φ (s⁻¹ * g.restrictScalars K * s) x =
    (φ s).symm (m.openEquiv g (φ s x))
  rw [map_mul, map_mul, map_inv, m.openEquiv_apply]
  rfl

end Nyll.NeukirchUchida.GaloisLevel

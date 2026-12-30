/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.FieldTheory.Separable
public import Mathlib.RingTheory.Ideal.Norm.RelNorm
public import Mathlib.RingTheory.Localization.FractionRing

/-!
# Relative norms of maximal ideals

Transport the separability hypothesis from the given fraction fields to Mathlib's
fraction fields before applying the relative ideal norm formula.
-/

@[expose] public section

namespace AlgebraicCurve

/-- The relative norm of a maximal ideal above `p` is `p` to the inertia degree. -/
theorem relNorm_eq_pow_of_isMaximal_of_isSeparable {R S : Type*} [CommRing R] [CommRing S]
    [IsDedekindDomain R] [IsDedekindDomain S] [Algebra R S] [Module.Finite R S]
    [Module.IsTorsionFree R S] (K L : Type*) [Field K] [Field L] [Algebra R K]
    [IsFractionRing R K] [Algebra S L] [IsFractionRing S L] [Algebra K L] [Algebra R L]
    [IsScalarTower R K L] [IsScalarTower R S L] [Algebra.IsSeparable K L]
    (P : Ideal S) (p : Ideal R) [P.LiesOver p] [P.IsMaximal] [p.IsMaximal] :
    Ideal.relNorm R P = p ^ P.inertiaDeg R := by
  let : Algebra (FractionRing R) (FractionRing S) := FractionRing.liftAlgebra R (FractionRing S)
  let baseEquiv := FractionRing.algEquiv R K
  let extensionEquiv := FractionRing.algEquiv S L
  have commute : (algebraMap K L).comp baseEquiv.toRingHom =
      extensionEquiv.toRingHom.comp (algebraMap (FractionRing R) (FractionRing S)) :=
    RingHom.ext (IsFractionRing.algEquiv_commutes baseEquiv extensionEquiv)
  have : Algebra.IsSeparable (FractionRing R) (FractionRing S) :=
    (Algebra.IsSeparable.iff_of_equiv_equiv baseEquiv.toRingEquiv extensionEquiv.toRingEquiv
      commute).mpr inferInstance
  exact Ideal.relNorm_eq_pow_of_isMaximal P p

end AlgebraicCurve

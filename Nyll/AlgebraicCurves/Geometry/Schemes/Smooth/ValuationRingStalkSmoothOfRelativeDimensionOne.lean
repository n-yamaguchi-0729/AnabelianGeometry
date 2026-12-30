/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.RingTheory.DiscreteValuationRing.TFAE
public import Mathlib.RingTheory.Unramified.LocalRing
public import Mathlib.Tactic.Algebraize
public import Mathlib.AlgebraicGeometry.FunctionField
import Nyll.AlgebraicCurves.Geometry.IsClosedSingletonNeGenericPoint
import Nyll.ValuedFieldTheory.Valuation.DiscreteValuationField.AlgebraStandardSmoothDVRLocalizationAtPrime

/-!
# Valuation stalks of integral smooth curves

The generic stalk is a field and every closed stalk is a discrete valuation ring.
-/

@[expose] public section

section ProofImplementation

namespace AlgebraicCurves.Geometry.Schemes.Proofs
namespace valuationRing_stalk_of_smoothOfRelativeDimension_one

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace SmoothCurveStalk

theorem valuationRing_of_surjective {A B : Type*} [CommRing A] [IsDomain A] [ValuationRing A]
    [CommRing B] [IsDomain B] (f : A →+* B) (hf : Function.Surjective f) : ValuationRing B :=
  Function.Surjective.valuationRing f hf

theorem valuationRing_localization_atPrime {R B : Type*} [CommRing R] [CommRing B]
    [Algebra R B] [IsDomain B] [IsNoetherianRing B] [Algebra.EssFiniteType R B]
    (q : Ideal B) [q.IsPrime] [Algebra.IsUnramifiedAt R q] (hp : (q.under R).IsPrincipal) :
    ValuationRing (Localization.AtPrime q) := by
  let := Localization.AtPrime.algebraOfLiesOver (q.under R) q
  let : IsNoetherianRing (Localization.AtPrime q) :=
    IsLocalization.isNoetherianRing q.primeCompl _ inferInstance
  apply ((tfae_of_isNoetherianRing_of_isLocalRing_of_isDomain (Localization.AtPrime q)).out 5 2).mp
  rw [← Algebra.IsUnramifiedAt.map_eq R (q.under R) q]
  exact hp.map_ringHom (algebraMap R (Localization.AtPrime q))

theorem isPrincipalIdealRing_mvPolynomial_fin_one (K : Type*) [Field K] :
    IsPrincipalIdealRing (MvPolynomial (Fin 1) K) :=
  let e := (MvPolynomial.uniqueAlgEquiv K (Fin 1)).symm
  IsPrincipalIdealRing.of_surjective e e.surjective

end SmoothCurveStalk

theorem _root_.AlgebraicGeometry.valuationRing_stalk_of_smoothOfRelativeDimension_one
    {K : Type u} [Field K] {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of K))
    [IsIntegral C] [SmoothOfRelativeDimension 1 c] (x : C) :
    ValuationRing (C.presheaf.stalk x) := by
  by_cases hx : x = genericPoint C
  · subst x
    exact ValuationRing.of_field C.functionField
  · have hclosed := AlgebraicCurve.isClosed_singleton_of_ne_genericPoint c x hx
    obtain ⟨U, _, V, hV, hxV, hVU, hstd⟩ :=
      SmoothOfRelativeDimension.exists_isStandardSmoothOfRelativeDimension
        (n := 1) (f := c) x
    have htop : U = ⊤ := by
      let : Subsingleton ↥(Spec (CommRingCat.of K)) :=
        inferInstanceAs (Subsingleton (PrimeSpectrum K))
      apply le_antisymm le_top
      intro y _
      exact Subsingleton.elim (c x) y ▸ hVU hxV
    subst U
    let e := (Scheme.ΓSpecIso (CommRingCat.of K)).symm.commRingCatIsoToRingEquiv
    let : Algebra K Γ(C, V) := ((c.appLE ⊤ V hVU).hom.comp e.toRingHom).toAlgebra
    have : Algebra.IsStandardSmoothOfRelativeDimension 1 K Γ(C, V) :=
      (hstd.comp (RingHom.IsStandardSmoothOfRelativeDimension.equiv e)).toAlgebra
    let y := hV.primeIdealOf ⟨x, hxV⟩
    let : y.asIdeal.IsMaximal := hV.primeIdealOf_isMaximal_of_isClosed ⟨x, hxV⟩ hclosed
    obtain ⟨hdom, hdvr⟩ :=
      Algebra.IsStandardSmoothOfRelativeDimension.isDiscreteValuationRing_localization_atPrime
        (k := K) y.asIdeal
    let hxy : hV.fromSpec y = x := hV.fromSpec_primeIdealOf ⟨x, hxV⟩
    have hIso : IsIso (hV.fromSpec.stalkMap y) :=
      (IsOpenImmersion.iff_isIso_stalkMap.mp hV.isOpenImmersion_fromSpec).2 y
    let chart := @asIso _ _ _ _ (hV.fromSpec.stalkMap y) hIso
    let f := (Spec.stalkIso Γ(C, V) y).symm ≪≫ chart.symm ≪≫
      C.presheaf.stalkCongr (Inseparable.of_eq hxy)
    exact Function.Surjective.valuationRing f.hom.hom f.commRingCatIsoToRingEquiv.surjective

end
end valuationRing_stalk_of_smoothOfRelativeDimension_one
end AlgebraicCurves.Geometry.Schemes.Proofs
end ProofImplementation

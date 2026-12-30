/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.GeometricFundamentalGroup.ComplexMonodromy.OpenChart.GenericFiniteness
public import Nyll.SchemeTheory.FiniteEtale.Basic
import Mathlib.RingTheory.Smooth.Flat
import Mathlib.RingTheory.Flat.TorsionFree

/-!
# A principal open over which an affine étale chart is finite

The restricted source remains integral, since the element inverted in
the base has nonzero image. The pullback square identifies both the
open immersion and the finite étale map as restrictions of the given
maps.
-/

@[expose] public section

namespace AnabelianGeometry.GeometricFundamentalGroup.ComplexMonodromy

open CategoryTheory AlgebraicGeometry TensorProduct

universe u

/-- An étale map between integral affines is finite étale after restriction
to a nonempty principal open of its target. The source of this restriction
is itself a nonempty integral open of the original source. -/
theorem exists_finiteEtale_affine_restriction (R S : Type u) [CommRing R] [CommRing S]
    [IsDomain R] [IsDomain S] [Algebra R S] [Algebra.Etale R S] :
    ∃ (r : R) (_ : r ≠ 0) (U : Scheme.{u}) (_ : IsIntegral U)
      (j : U ⟶ Spec (.of S)) (_ : IsOpenImmersion j) (q : U ⟶ Spec (.of (Localization.Away r))),
      IsFiniteEtale q ∧ IsPullback q j
        (Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away r))))
        (Spec.map (CommRingCat.ofHom (algebraMap R S))) := by
  obtain ⟨r, hr, hfin⟩ := exists_finite_baseChange_away_of_etale R S
  let A := Localization.Away r
  let B := A ⊗[R] S
  let : Algebra S B := Algebra.TensorProduct.rightAlgebra
  have hne : algebraMap R S r ≠ 0 :=
    (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective R S)).mpr hr
  have : IsLocalization.Away (algebraMap R S r) B := IsLocalization.Away.tensorRight r A
  have : IsDomain B := IsLocalization.Away.isDomain B hne
  let j := Spec.map (CommRingCat.ofHom (algebraMap S B))
  let q := Spec.map (CommRingCat.ofHom (algebraMap A B))
  have hj : IsOpenImmersion j := IsOpenImmersion.of_isLocalization (algebraMap R S r)
  have hq : IsFiniteEtale q := IsFiniteEtale.SpecMap_iff.mpr
    (RingHom.finiteEtale_algebraMap_iff.mpr ⟨Algebra.Etale.baseChange R S A, hfin⟩)
  refine ⟨r, hr, Spec (.of B), inferInstance, j, hj, q, hq, ?_⟩
  exact isPullback_SpecMap_of_isPushout _ _ _ _ (CommRingCat.isPushout_tensorProduct R A S)

end AnabelianGeometry.GeometricFundamentalGroup.ComplexMonodromy

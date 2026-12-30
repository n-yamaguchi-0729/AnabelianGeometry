/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.StrictHenselian.GeometricStalkFlat
public import StacksFrontier.RingTheory.GeometricallyNormal.TFAE
import StacksFrontier.RingTheory.Henselian.PermanenceOfProperties.NormalityAndDimension

/-! # Normality of the geometric stalk over a normal domain -/

@[expose] public section

open AlgebraicGeometry CategoryTheory

namespace EtaleFundamentalGroups.StrictHenselian

universe u

variable {R Ω : Type u} [CommRing R] [IsDomain R] [IsIntegrallyClosed R]
  [Field Ω] (φ : R →+* Ω)

/-- Normality ascends along the ind-étale algebra of germs. As the stalk
is local, this gives both the domain and integral closedness assertions. -/
private theorem normalGerms :
    let H := geometricStalk (Spec.map (CommRingCat.ofHom φ))
    IsDomain H ∧ IsIntegrallyClosed H := by
  intro H
  let : Algebra R H := (geometricStalkStructureMap φ).toAlgebra
  have h : IsNormalRing H :=
    isNormalRing_of_ind_etale R H (IsNormalRing.of_isIntegrallyClosed R)
      (geometricStalk_ind_etale φ)
  exact h.of_isLocalRing

instance geometricStalk_isDomain_of_normal :
    IsDomain (geometricStalk (Spec.map (CommRingCat.ofHom φ))) :=
  (normalGerms φ).1

instance geometricStalk_isIntegrallyClosed_of_normal :
    IsIntegrallyClosed (geometricStalk (Spec.map (CommRingCat.ofHom φ))) :=
  (normalGerms φ).2

end EtaleFundamentalGroups.StrictHenselian

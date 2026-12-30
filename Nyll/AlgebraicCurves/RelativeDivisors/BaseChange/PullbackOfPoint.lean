/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.RelativeDivisors.PointSums.RelEffCartierDivOfPoint

/-! # Naturality of the point family -/

@[expose] public section

open CategoryTheory Stacks.Hilbert

universe u

namespace AlgebraicGeometry.RelEffCartierDiv

theorem pullbackAlong_ofPoint {𝒞 S : Scheme.{u}} (f :
  𝒞 ⟶ S) [IsSeparated f] {T T' : Scheme.{u}} {g : T ⟶ S}
    {g' : T' ⟶ S} (a : T' ⟶ 𝒞) (ha : a ≫ f = g') (φ : T ⟶ T') (hφ : φ ≫ g' = g) :
    (RelEffCartierDiv.ofPoint f a ha).pullbackAlong φ hφ =
      RelEffCartierDiv.ofPoint f (φ ≫ a) (by rw [Category.assoc, ha, hφ]) := by
  let x : Over.mk g' ⟶ Over.mk f := Over.homMk a ha
  let b : Over.mk g ⟶ Over.mk g' := Over.homMk φ hφ
  have : IsClosedImmersion (pointGraph (Over.mk f) (Over.mk g') x) :=
    isClosedImmersion_graphOver f a ha
  exact RelEffCartierDiv.ext (pointIdeal_comap_familyBaseChangeMap (Over.mk f) b x)

end AlgebraicGeometry.RelEffCartierDiv

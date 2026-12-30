/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Differentials.Local.Order
public import Nyll.AlgebraicCurves.Divisors.Maps.Maps

/-!
# Transport of the coordinate differential through restriction of places
-/

@[expose] public section

open KaehlerDifferential
namespace AlgebraicCurve

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

namespace Place

variable (v : Place K F)

theorem dCoord_eq : v.dCoord = KaehlerDifferential.D K F v.uniformizer :=
  rfl

end Place

open scoped AlgebraicCurve.Place in
/-- The image of a local generator, recorded with its formula in the extension. -/
noncomputable def Place.restrictedGenerator (F : Type*) {F' : Type*}
    [Field F] [Field F'] [Algebra K F] [Algebra K F'] [Algebra F F']
    [IsScalarTower K F F'] [Algebra.IsIntegral F F']
    (w : Place K F') :
    {η : Ω[F'⁄K] // KaehlerDifferential.map K K F F' (w.restrict F).dCoord = η} :=
  ⟨_, KaehlerDifferential.map_D K K F F' (w.restrict F).uniformizer⟩

open scoped AlgebraicCurve.Place in
/-- Restriction of the coordinate differential. -/
noncomputable def Place.restrictDCoord (F : Type*) {F' : Type*}
    [Field F] [Field F'] [Algebra K F] [Algebra K F'] [Algebra F F']
    [IsScalarTower K F F'] [Algebra.IsIntegral F F']
    (w : Place K F') : Ω[F'⁄K] :=
  (w.restrictedGenerator F).val

open scoped AlgebraicCurve.Place in
theorem Place.map_dCoord_restrict (F : Type*) {F' : Type*}
    [Field F] [Field F'] [Algebra K F] [Algebra K F'] [Algebra F F']
    [IsScalarTower K F F'] [Algebra.IsIntegral F F']
    (w : Place K F') :
    KaehlerDifferential.map K K F F' (w.restrict F).dCoord = w.restrictDCoord F :=
  (w.restrictedGenerator F).property

end AlgebraicCurve

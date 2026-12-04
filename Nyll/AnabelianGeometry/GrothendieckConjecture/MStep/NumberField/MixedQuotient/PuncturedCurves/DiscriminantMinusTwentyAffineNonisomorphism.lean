/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Models.Construction.WeierstrassAffineSchemeIsomorphism
public import Nyll.AnabelianGeometry.GrothendieckConjecture.MStep.NumberField.MixedQuotient.PuncturedCurves.DiscriminantMinusTwentyEllipticEquations

/-! # Nonisomorphism of the two discriminant −20 affine curves -/

public section

open CategoryTheory WeierstrassCurve

noncomputable section

namespace AnabelianGeometry.PuncturedElliptic

/-- The two affine curves are nonisomorphic even over an algebraic closure. -/
theorem discriminantMinusTwenty_affineBaseChange_not_iso {K : Type} [Field K] [CharZero K] {b : K}
    (hb : b ^ 4 - 20 * b ^ 3 + 182 * b ^ 2 - 180 * b + 81 = 0) :
    let L := AlgebraicClosure K
    let W := (discriminantMinusTwentySource b).baseChange L
    let W' := (discriminantMinusTwentyTarget b).baseChange L
    ∀ I : W.affineScheme ≅ W'.affineScheme,
      I.hom ≫ W'.affineSchemeToBase ≠ W.affineSchemeToBase := by
  let : (discriminantMinusTwentySource b).IsElliptic := discriminantMinusTwentySource_isElliptic hb
  let : (discriminantMinusTwentyTarget b).IsElliptic := discriminantMinusTwentyTarget_isElliptic hb
  exact affineScheme_baseChange_not_iso_of_j_ne (L := AlgebraicClosure K)
    (discriminantMinusTwentySource b) (discriminantMinusTwentyTarget b)
    rfl rfl rfl rfl (discriminantMinusTwenty_j_ne hb)

end AnabelianGeometry.PuncturedElliptic

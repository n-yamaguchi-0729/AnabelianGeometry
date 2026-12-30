/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Places.Evaluation.Evaluation
public import Nyll.AlgebraicCurves.Divisors.Maps.Maps

/-! # Descending rationality along the residue field embedding -/

@[expose] public section

namespace AlgebraicCurve.Place

/-- Rationality above a place means both that the place is rational and that
the residue field map is onto. -/
theorem isRational_iff_restrict_and_inertiaDeg_one {K F F' : Type*} [Field K]
    [Field F] [Field F'] [Algebra K F] [Algebra K F'] [Algebra F F'] [IsScalarTower K F F']
    [Algebra.IsIntegral F F'] (w : Place K F') :
    w.IsRational ↔ (w.restrict F).IsRational ∧ w.inertiaDeg F = 1 := by
  let L := (w.restrict F).ResidueField
  let i := algebraMap L w.ResidueField
  have fact (c : K) : algebraMap K w.ResidueField c = i (algebraMap K L c) :=
    IsScalarTower.algebraMap_apply K L w.ResidueField c
  change w.IsRational ↔ (w.restrict F).IsRational ∧ Module.finrank L w.ResidueField = 1
  rw [Algebra.finrank_eq_one_iff_bijective_algebraMap]
  constructor
  · intro onto
    refine ⟨?_, i.injective, ?_⟩
    · intro x
      obtain ⟨c, hc⟩ := onto (i x)
      exact ⟨c, i.injective ((fact c).symm.trans hc)⟩
    · intro x
      obtain ⟨c, hc⟩ := onto x
      exact ⟨algebraMap K L c, (fact c).symm.trans hc⟩
  · rintro ⟨base, _, onto⟩ x
    obtain ⟨y, hy⟩ := onto x
    obtain ⟨c, hc⟩ := base y
    exact ⟨c, (fact c).trans ((congrArg i hc).trans hy)⟩

theorem isRational_restrict {K F F' : Type*}
    [Field K] [Field F] [Field F'] [Algebra K F] [Algebra K F'] [Algebra F F']
    [IsScalarTower K F F'] [Algebra.IsIntegral F F'] (w : Place K F') (hw : w.IsRational) :
    (w.restrict F).IsRational :=
  ((w.isRational_iff_restrict_and_inertiaDeg_one (F := F)).mp hw).1

end AlgebraicCurve.Place

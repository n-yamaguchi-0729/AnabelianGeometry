/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import StacksFrontier.AlgebraicGeometry.Properties.ReducedClosedSubscheme

/-!
# Kernel ideals of maps from reduced schemes
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme.IdealSheafData

/-- An ideal sheaf is contained in the kernel of a map from a reduced scheme when the image
of the map lies in the support of the ideal sheaf. -/
theorem le_ker_of_range_subset_support {X T : Scheme.{u}} [IsReduced T]
    (I : X.IdealSheafData) (f : T ⟶ X) (hf : Set.range f ⊆ (I.support : Set X)) :
    I ≤ f.ker := by
  obtain ⟨g, hg⟩ := (I.exists_lift_subschemeι_iff_range_subset_support f).2 hf
  simpa only [hg, ker_subschemeι] using g.le_ker_comp I.subschemeι

end AlgebraicGeometry.Scheme.IdealSheafData

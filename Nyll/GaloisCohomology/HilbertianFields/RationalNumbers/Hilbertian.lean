/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.HilbertianFields.RationalNumbers.Specialization
public import Nyll.GaloisCohomology.HilbertianFields.Specialization.Criteria

/-!
# Hilbert irreducibility over the rationals

The simultaneous specialization theorem in finitely many parameters follows
from the integral no-root theorem and the Hilbert point criterion.
-/

@[expose] public section

namespace HilbertianFields

/-- **Hilbert's irreducibility theorem.** The field of rational numbers is Hilbertian. -/
theorem isHilbertian_rat : IsHilbertian ℚ :=
  isHilbertian_iff_no_root.mpr fun _ _ => exists_eval_no_root_rat

end HilbertianFields

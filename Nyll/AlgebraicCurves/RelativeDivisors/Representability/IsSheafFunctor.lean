/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.RelativeDivisors.Representability.RelEffCartierDivFunctor
public import StacksFrontier.AlgebraicGeometry.Picard.HilbertFunctorZariskiSheaf

/-! # Zariski descent for the total divisor functor -/

@[expose] public section

open CategoryTheory Stacks.Hilbert

universe u

namespace AlgebraicGeometry.RelEffCartierDiv

variable {𝒞 S : Scheme.{u}} (f : 𝒞 ⟶ S) (r : ℕ)

/-- Keep the structure map of the test scheme and identify the family in each fibre. -/
noncomputable def totalHilbertIso :
    functor f r ≅ Stacks.Sites.totalPresheaf (hilbertFunctorOfRank (Over.mk f) r) :=
  NatIso.ofComponents (fun T =>
    (Equiv.sigmaCongrRight (fun g : T.unop ⟶ S => hilbertEquiv f g r)).toIso) (by
      intro T T' φ
      apply ConcreteCategory.hom_ext
      rintro ⟨g, D⟩
      rfl)

/-- Descent follows from the Zariski sheaf theorem for the total Hilbert presheaf. -/
theorem isSheaf_functor : Presieve.IsSheaf Scheme.zariskiTopology (functor f r) := by
  rw [← isSheaf_iff_isSheaf_of_type, Presheaf.isSheaf_of_iso_iff (totalHilbertIso f r),
    isSheaf_iff_isSheaf_of_type]
  exact isSheaf_zariskiTopology_totalPresheaf_hilbertFunctorOfRank (Over.mk f) r

end AlgebraicGeometry.RelEffCartierDiv

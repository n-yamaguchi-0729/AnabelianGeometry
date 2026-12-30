/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Divisors.PointedPicard
public import Nyll.AlgebraicCurves.FunctionFields.Transcendence.CurveOver

/-! # The pointed Picard homomorphism of a principal-divisor comparison -/

public section

open AlgebraicCurve

namespace AlgebraicCurve.Divisor

variable {K F G : Type*} [Field K] [IsAlgClosed K] [Field F] [Field G]
  [Algebra K F] [Algebra K G] [IsCurveOver K F] [IsCurveOver K G]

/-- Project the map on ordinary divisor classes to degree zero at the chosen base point.
The resulting homomorphism carries each pointed Abel class to its prescribed image. -/
theorem exists_pic0Hom_of_principal (e : Place K F ≃ Place K G)
    (he : ∀ D : Divisor K F, IsPrincipal (Finsupp.domCongr e D) ↔ D.IsPrincipal)
    (p : Place K F) :
    ∃ φ : Pic0 K F →+ Pic0 K G, ∀ P,
      Pic0.placeDifference (e p) (IsCurveOver.deg_eq_one_of_isAlgClosed _) (e P) =
        φ (Pic0.placeDifference p (IsCurveOver.deg_eq_one_of_isAlgClosed _) P) := by
  let u : Pic K F →+ Pic K G :=
    QuotientAddGroup.lift principal
      ((QuotientAddGroup.mk' principal).comp (Finsupp.domCongr e).toAddMonoidHom)
      (fun D hD => (QuotientAddGroup.eq_zero_iff (Finsupp.domCongr e D)).mpr
        (mem_principal.mpr ((he D).mpr (mem_principal.mp hD))))
  have hu (P : Place K F) (n : ℤ) :
      u (H1Gm.mk (Finsupp.single P n)) = H1Gm.mk (Finsupp.single (e P) n) :=
    congrArg H1Gm.mk (Finsupp.equivMapDomain_single e P n)
  let a := Pic0.pointedClass (e p) (IsCurveOver.deg_eq_one_of_isAlgClosed _)
  refine ⟨a.comp (u.comp (H1Gm.ofPic0 K F)), fun P => ?_⟩
  refine (Pic0.pointedClass_ofPic0 (e p) (IsCurveOver.deg_eq_one_of_isAlgClosed _) _).symm.trans ?_
  simp only [AddMonoidHom.comp_apply, Pic0.ofPic0_placeDifference,
    IsCurveOver.deg_eq_one_of_isAlgClosed, map_sub u, hu, a]

end AlgebraicCurve.Divisor

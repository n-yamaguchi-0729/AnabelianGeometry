module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.GeometricKernel.CenterFree
public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.Descent.OpenBaseChange
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.GenusZeroHyperbolicCurve

/-! # The center of the full geometric kernel in genus zero -/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open AlgebraicGeometry.SmoothProperCurve EtaleFundamentalGroups
open AnabelianGeometry.ArithmeticIsomorphisms

namespace AnabelianGeometry.WeightFiltration

/-- The original full geometric kernel of a hyperbolic genus-zero curve
has trivial center at every geometric base point. -/
theorem GenusZeroHyperbolicCurve.arithmeticKernel_center_eq_bot
    {k : Type} [Field k] [CharZero k] (X : GenusZeroHyperbolicCurve k)
    {Ω : Type} [Field Ω] [IsSepClosed Ω] (x : Spec (.of Ω) ⟶ X.toScheme) :
    Subgroup.center
      (arithmeticFundamentalGroupHom k (AlgebraicClosure k) X.toBase x).toMonoidHom.ker = ⊥ := by
  apply arithmeticFundamentalGroupKernel_center_eq_bot k X.compactificationToBase X.openCurve.ι x
  let c := X.compactificationToBase
  let s := specMap k (AlgebraicClosure k)
  let U := X.openCurve
  let Z := pullback c s
  let V := pullback.fst c s ⁻¹ᵁ U
  let T := openBaseChangeIso c s U
  let j := coefficientModelMap s c U.ι ≫ (pullbackSymmetry s c).hom
  have hj : j = T.hom ≫ V.ι := by
    apply pullback.hom_ext
    · rw [show j ≫ pullback.fst c s = pullback.snd s (U.ι ≫ c) ≫ U.ι from by
            simp only [j, Category.assoc, pullbackSymmetry_hom_comp_fst,
              coefficientModelMap, pullback.lift_snd],
          Category.assoc, openBaseChangeIso_hom_comp_ambient]
    · rw [show j ≫ pullback.snd c s = pullback.fst s (U.ι ≫ c) from by
            simp only [j, Category.assoc, pullbackSymmetry_hom_comp_snd,
              coefficientModelMap, pullback.lift_fst],
          Category.assoc, openBaseChangeIso_hom_comp_base]
  have hrange : Set.range j = (V : Set Z) := by
    rw [hj]
    change Set.range (V.ι ∘ T.hom) = _
    have hsurj : Function.Surjective T.hom := T.hom.homeomorph.surjective
    rw [Set.range_comp, Set.range_eq_univ.mpr hsurj, Set.image_univ]
    exact Scheme.Opens.range_ι V
  change 0 < 2 * (geometricGenus k c : ℤ) +
    (Nat.card {y : closedPoints Z // y.val ∉ Set.range j} : ℤ) - 2
  rw [hrange, show geometricGenus k c = 0 from X.genusZero]
  have hpunctures : 3 ≤ Nat.card {y : closedPoints Z // y.val ∉ (V : Set Z)} :=
    X.hyperbolic
  omega

end AnabelianGeometry.WeightFiltration

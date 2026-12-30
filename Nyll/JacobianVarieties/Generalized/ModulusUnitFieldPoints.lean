/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JacobianVarieties.Generalized.ModulusUnitGroupRepresentation
public import Nyll.SchemeTheory.Affine.AffineFppfComparisonUnit
public import Nyll.SchemeTheory.Affine.WeilRestriction.ScalarQuotientFieldPoints

/-! # Actual units modulo scalars at ground-field points of the modulus-unit sheaf -/

@[expose] public section

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Opposite Module
open SchemeTheory.Affine SchemeTheory.Affine.FiniteScheme

attribute [local instance] filteredCommGrpHasColimitsOfShape

namespace AlgebraicGeometry.GeneralizedJacobian.ScalarFrames

variable {K : Type u} [Field K] {Y : Scheme.{u}}
  (q : Y ⟶ Spec (.of K)) [IsFinite q]

include q in
private theorem typeUnitSheafification_app_bijective
    {n : ℕ} (b : Basis (Fin (n + 1)) K (coordinateAlgebra q)) :
    let J := Scheme.fppfTopology.over (Spec (.of K))
    Function.Bijective ((toSheafify J (liftedModulusUnitQuotientPresheaf q)).app
      (op (Over.mk (𝟙 (Spec (.of K)))))) := by
  let R := CommRingCat.of K
  let J := Scheme.fppfTopology.over (Spec R)
  let F := ScalarQuotientSchemePresheaf.liftedGroupPresheaf K (coordinateAlgebra q) ⋙
    forget CommGrpCat.{u + 1}
  let G := liftedModulusUnitQuotientPresheaf q
  let t := 𝟙 (Spec R)
  let T := op (Over.mk t)
  let V : affineHomProperty.Over ⊤ (Spec R) :=
    MorphismProperty.Over.mk ⊤ t (isAffineHom_of_isAffine t)
  let e := affineRestrictionIsoOfSpecRestriction R (scalarQuotientLiftedAffineIso q)
  let E := fppfSheafificationIsoOfAffineRestriction R e
  have h := NatTrans.congr_app (fppfSheafificationIsoOfAffineRestriction_toSheafify R e) (op V)
  change (toSheafify J F).app T ≫ E.hom.hom.app T =
    e.hom.app (op V) ≫ (toSheafify J G).app T at h
  have hF := ScalarQuotientSchemePresheaf.toSheafify_bijective_app_of_field b t
  have hE : Function.Bijective (E.hom.hom.app T) := by
    exact ConcreteCategory.bijective_of_isIso
      (((sheafToPresheaf J (Type (u + 1))).mapIso E).app T).hom
  have hC : Function.Bijective (e.hom.app (op V) ≫ (toSheafify J G).app T) := by
    rw [← h]
    exact hE.comp hF
  exact (Function.Bijective.of_comp_iff _ (ConcreteCategory.bijective_of_isIso
    (e.hom.app (op V)))).mp hC

private theorem modulusUnitQuotient_toSheafify_field_bijective_of_basis
    {n : ℕ} (b : Basis (Fin (n + 1)) K (coordinateAlgebra q)) :
    let J := Scheme.fppfTopology.over (Spec (.of K))
    Function.Bijective ((toSheafify J (liftedModulusUnitQuotientGroupPresheaf q)).app
      (op (Over.mk (𝟙 (Spec (.of K)))))).hom := by
  let J := Scheme.fppfTopology.over (Spec (.of K))
  let T := op (Over.mk (𝟙 (Spec (.of K))))
  let P := liftedModulusUnitQuotientGroupPresheaf q
  let e := modulusUnitQuotientGroupSheafForgetIso q
  have h := NatTrans.congr_app
    (sheafComposeIso_inv_fac J (forget CommGrpCat.{u + 1}) P) T
  have hc : (e.hom.app T) ∘ ((toSheafify J P).app T).hom =
      (toSheafify J (liftedModulusUnitQuotientPresheaf q)).app T :=
    funext (fun x => ConcreteCategory.congr_hom h x)
  have hbij := typeUnitSheafification_app_bijective q b
  change Function.Bijective ((toSheafify J (liftedModulusUnitQuotientPresheaf q)).app T) at hbij
  rw [← hc] at hbij
  exact (Function.Bijective.of_comp_iff' (ConcreteCategory.bijective_of_isIso
    (e.hom.app T)) _).mp hbij

/-- The fppf unit-quotient sheaf over the original field of a nonempty finite
modulus has exactly the group of actual modulus units modulo scalars. -/
theorem modulusUnitQuotient_toSheafify_field_bijective [Nonempty Y] :
    let J := Scheme.fppfTopology.over (Spec (.of K))
    Function.Bijective ((toSheafify J (liftedModulusUnitQuotientGroupPresheaf q)).app
      (op (Over.mk (𝟙 (Spec (.of K)))))).hom := by
  obtain ⟨z⟩ := ‹Nonempty Y›
  have : Nontrivial (coordinateAlgebra q) :=
    (Y.presheaf.germ ⊤ z trivial).hom.domain_nontrivial
  obtain ⟨n, hn⟩ :=
    Nat.exists_eq_succ_of_ne_zero (Module.finrank_pos (R := K) (M := coordinateAlgebra q)).ne'
  exact modulusUnitQuotient_toSheafify_field_bijective_of_basis q
    ((Module.finBasis K (coordinateAlgebra q)).reindex (finCongr hn))

end AlgebraicGeometry.GeneralizedJacobian.ScalarFrames

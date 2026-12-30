/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
public import Nyll.SchemeTheory.Fibers.SchemeFibreEndo
public import Nyll.SchemeTheory.GroupSchemes.RelativeGroupLaw.BaseChange

import Mathlib.Algebra.Group.Hom.Defs

/-! # Multiplication on relative groups after base change -/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra

universe u

namespace GoodReductionJacobian.RelativeGroupLaw

section BaseChange

variable {R : Type u} [CommRing R] {R' : Type u} [CommRing R']
variable (ι : Spec (CommRingCat.of R') ⟶ Spec (CommRingCat.of R))
variable {A : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of R)}

/-- Projection to the original group preserves repeated multiplication of points. -/
theorem baseChangePointToBase_nsmul (G : RelativeGroupLaw R f) {T : Scheme.{u}}
    (t' : T ⟶ Spec (CommRingCat.of R')) (n : ℕ) (x : SchemeHomOver t' (baseChangeStr ι f)) :
    baseChangePointToBase ι ((G.baseChange ι).nsmul t' n x) =
      G.nsmul (t' ≫ ι) n (baseChangePointToBase ι x) := by
  let : Group (SchemeHomOver t' (baseChangeStr ι f)) := (G.baseChange ι).pointGroup t'
  let : Group (SchemeHomOver (t' ≫ ι) f) := G.pointGroup (t' ≫ ι)
  let p : SchemeHomOver t' (baseChangeStr ι f) →* SchemeHomOver (t' ≫ ι) f :=
    MonoidHom.mk' (baseChangePointToBase ι) (G.baseChangePointToBase_mul ι t')
  have h := map_pow p x n
  change baseChangePointToBase ι (x ^ n) = (baseChangePointToBase ι x) ^ n at h
  simpa only [(G.baseChange ι).pointGroup_pow_eq_nsmul, G.pointGroup_pow_eq_nsmul] using h

/-- Repeated multiplication on base-changed points is the lift of multiplication on the base. -/
theorem baseChange_nsmul (G : RelativeGroupLaw R f) {T : Scheme.{u}}
    (t' : T ⟶ Spec (CommRingCat.of R')) (n : ℕ) (x : SchemeHomOver t' (baseChangeStr ι f)) :
    (G.baseChange ι).nsmul t' n x =
      baseChangePointOfBase ι (G.nsmul _ n (baseChangePointToBase ι x)) := by
  have h := congrArg (baseChangePointOfBase ι) (G.baseChangePointToBase_nsmul ι t' n x)
  simpa only [baseChangePointOfBase_toBase] using h

/-- The multiplication morphism after base change is the induced pullback map. -/
theorem baseChange_schemeNsmul_comp_fst_and_eq_pullback_map (G : RelativeGroupLaw R f) (n : ℕ) :
    (G.baseChange ι).schemeNsmul n ≫ pullback.fst f ι = pullback.fst f ι ≫ G.schemeNsmul n ∧
    (G.baseChange ι).schemeNsmul n ≫ pullback.snd f ι = pullback.snd f ι ∧
    (G.baseChange ι).schemeNsmul n =
      pullback.map f ι f ι (G.schemeNsmul n) (𝟙 _) (𝟙 _)
        (by rw [Category.comp_id, G.schemeNsmul_over])
        (by rw [Category.comp_id, Category.id_comp]) := by
  have hfst : (G.baseChange ι).schemeNsmul n ≫ pullback.fst f ι =
      pullback.fst f ι ≫ G.schemeNsmul n := by
    have h := congrArg Subtype.val (G.baseChangePointToBase_nsmul ι
      (baseChangeStr ι f) n idPoint)
    simpa only [baseChangePointToBase_coe, G.nsmul_point_coe, Category.id_comp] using! h
  have hsnd := (G.baseChange ι).schemeNsmul_over n
  refine ⟨hfst, hsnd, pullback.hom_ext ?_ ?_⟩
  · exact hfst.trans (pullback.lift_fst _ _ _).symm
  · exact hsnd.trans ((pullback.lift_snd _ _ _).trans (Category.comp_id _)).symm

end BaseChange

variable {R : Type u} [CommRing R] {A : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of R)}

/-- Repeated multiplication on a residue-field fibre uses the original relative point law. -/
theorem fibre_nsmul (G : RelativeGroupLaw R f) (s : (Spec (CommRingCat.of R) : Scheme.{u}))
    {T : Scheme.{u}} (t' : T ⟶ Spec (CommRingCat.of (baseResidueField s))) (n : ℕ)
    (x : SchemeHomOver t' (fibreStr f s)) :
    (G.fibre s).nsmul t' n x = fibrePointOfBase s (G.nsmul _ n (fibrePointToBase s x)) := by
  rw [G.fibre_eq_baseChange s]
  exact G.baseChange_nsmul (basePointInclusion s) t' n x

/-- Multiplication on the residue-field fibre is the induced endomorphism of that fibre. -/
theorem fibre_schemeNsmul_eq_schemeFibreEndo
    (G : RelativeGroupLaw R f) (s : (Spec (CommRingCat.of R) : Scheme.{u})) (n : ℕ) :
    (G.fibre s).schemeNsmul n = schemeFibreEndo f (G.schemeNsmul n) (G.schemeNsmul_over n) s := by
  rw [G.fibre_eq_baseChange s]
  have h := baseChange_schemeNsmul_comp_fst_and_eq_pullback_map (basePointInclusion s) G n
  refine pullback.hom_ext ?_ ?_
  · exact h.1.trans (schemeFibreEndo_fst f _ (G.schemeNsmul_over n) s).symm
  · exact h.2.1.trans (schemeFibreEndo_snd f _ (G.schemeNsmul_over n) s).symm

/-- Multiplication is surjective precisely when each restriction to a fibre is. -/
theorem surjective_schemeNsmul_iff (G : RelativeGroupLaw R f) (n : ℕ) :
    Surjective (G.schemeNsmul n) ↔
      ∀ s : (Spec (CommRingCat.of R) : Scheme.{u}), Surjective ((G.fibre s).schemeNsmul n) := by
  simp only [G.fibre_schemeNsmul_eq_schemeFibreEndo]
  refine ⟨fun h s => ?_, surjective_of_forall_surjective_schemeFibreEndo f _ (G.schemeNsmul_over n)⟩
  exact MorphismProperty.of_isPullback (P := @Surjective)
    (isPullback_schemeFibreEndo f _ (G.schemeNsmul_over n) s).flip h

theorem surjective_schemeNsmul_of_forall_surjective_fibre_schemeNsmul
    {R : Type u} [CommRing R] {A : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of R)}
    (G : RelativeGroupLaw R f) (n : ℕ)
    (hfib : ∀ s : (Spec (CommRingCat.of R) : Scheme.{u}), Surjective ((G.fibre s).schemeNsmul n)) :
    Surjective (G.schemeNsmul n) :=
  (G.surjective_schemeNsmul_iff n).mpr hfib

end GoodReductionJacobian.RelativeGroupLaw

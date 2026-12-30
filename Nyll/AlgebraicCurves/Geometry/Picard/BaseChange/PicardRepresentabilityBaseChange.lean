/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.CategoryTheory.SchemeHomOver
public import Nyll.AlgebraicCurves.Geometry.Picard.Functor.Functor
public import Nyll.AlgebraicCurves.Geometry.Picard.Representability.Representation
public import Nyll.AlgebraicCurves.Geometry.Picard.AlgebraicEquivalence.AlgEquivZeroCut
public import Nyll.AlgebraicCurves.Geometry.Curves.SmoothProperCurveBase
public import Nyll.AlgebraicCurves.Geometry.Picard.RelSubPic.BaseChange
public import Nyll.AlgebraicCurves.Geometry.Picard.BaseChange.RelativePic0DesignationBaseChange
public import Nyll.AlgebraicCurves.Geometry.Picard.Representability.RepresentsRelSubPicBaseChange
public import Nyll.AlgebraicCurves.Geometry.Picard.RelSubPic.Presheaf
public import Nyll.AlgebraicCurves.Geometry.Deformation.RigKerDualNumberBaseTransport

/-! # Representability after extending scalars

The equivalence on classes intertwines pullback and the restriction of
points. Transport the old unique-existence statement along the slice
adjunction, using the same criterion to identify the zero section.
-/

public section

universe u

open CategoryTheory CategoryTheory.Limits NeronModelInfra GoodReductionJacobian

namespace AlgebraicGeometry.RelPicard

open SmoothProperCurve BaseChange

theorem exists_representsRelSubPic_baseChange
    (R : Type u) [CommRing R] {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of R))
    (ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) c)
    (D : RelativePic0Designation R c) (h : RepresentsRelSubPic c ε (algEquivZeroCut c ε) D)
    (R' : Type u) [CommRing R'] [Algebra R R'] :
    ∃ h' : RepresentsRelSubPic (baseChange R c R') (sectionBaseChange R' ε)
        (algEquivZeroCut (baseChange R c R') (sectionBaseChange R' ε)) (D.baseChange R'),
      Nonempty (h'.poincare.L ≅ (BaseChange.ofR c ε R'
        (h.poincare.pullbackAlong
          ⟨pullback.fst D.toBase (specMap R R'), pullback.condition⟩)).L) := by
  let b := specMap R R'
  let π : SchemeHomOver ((D.baseChange R').toBase ≫ b) D.toBase :=
    ⟨pullback.fst _ _, pullback.condition⟩
  let L := h.poincare.pullbackAlong π
  let P := ofR c ε R' L
  have test {T : Scheme.{u}} (t : T ⟶ Spec (.of R'))
      (N : RigidifiedLineBundle (baseChange R c R') (sectionBaseChange R' ε) t)
      (g : SchemeHomOver t (D.baseChange R').toBase) :
      Nonempty ((P.pullbackAlong g).L ≅ N.L) ↔
        Nonempty ((h.poincare.pullbackAlong
          (RelativeGroupLaw.pullbackPoints b D.toBase t g)).L ≅ (toR c ε R' N).L) := by
    have natural : classesEquiv c ε R' t (Quotient.mk _ (P.pullbackAlong g)) =
        Quotient.mk _ (h.poincare.pullbackAlong
          (RelativeGroupLaw.pullbackPoints b D.toBase t g)) := by
      change classesEquiv c ε R' t (RigidifiedLineBundle.classesMap g
        ((classesEquiv c ε R' (D.baseChange R').toBase).symm (Quotient.mk _ L))) = _
      erw [classesEquiv_classesMap, Equiv.apply_symm_apply]
      exact Quotient.sound ⟨h.poincare.pullbackAlongPullbackAlongIso π (overR R' g)⟩
    have eq : classesEquiv c ε R' t (Quotient.mk _ (P.pullbackAlong g)) =
        classesEquiv c ε R' t (Quotient.mk _ N) ↔
        Quotient.mk _ (P.pullbackAlong g) = Quotient.mk _ N :=
      (classesEquiv c ε R' t).injective.eq_iff
    rw [natural] at eq
    exact ⟨fun i => Quotient.exact (eq.mpr (Quotient.sound i)),
      fun i => Quotient.exact (eq.mp (Quotient.sound i))⟩
  let D' := D.baseChange R'
  let cut := algEquivZeroCut (baseChange R c R') (sectionBaseChange R' ε)
  let F := relSubPicPresheaf _ _ cut
  have mem : cut.P D'.toBase P := by
    apply (fibrewiseAlgEquivZero_toR_iff c ε R' P).mp
    exact (algEquivZeroCut c ε).congr _ L _ ⟨(toR_ofR_iso c ε R' L).symm⟩
      ((algEquivZeroCut c ε).pullback_mem _ _ π _ h.poincare_mem)
  let u : F.obj (Opposite.op (Over.mk D'.toBase)) := ⟨Quotient.mk _ P, mem⟩
  let repr : F.RepresentableBy (Over.mk D'.toBase) := {
    homEquiv {X} := Equiv.ofBijective (fun g => F.map g.op u) (by
      apply (Function.bijective_iff_existsUnique _).mpr
      intro x
      let t := X.hom
      obtain ⟨N, eq⟩ := Quotient.mk_surjective x.val
      have hN : cut.P t N := (congrArg (cut.onClasses t) eq.symm).mp x.property
      have unique := h.univ (t ≫ b) (toR c ε R' N)
        ((fibrewiseAlgEquivZero_toR_iff c ε R' N).mpr hN)
      refine (((triangleEquiv t D'.toBase).symm.trans
        (RelativeGroupLaw.pullbackPoints b D.toBase t)).existsUnique_congr ?_).mpr unique
      intro g
      refine Iff.trans ?_ (test t N ((triangleEquiv t D'.toBase).symm g))
      constructor
      · intro e
        exact Quotient.exact ((congrArg Subtype.val e).trans eq.symm)
      · intro iso
        exact Subtype.ext ((Quotient.sound iso).trans eq))
    homEquiv_comp := by
      intro X Y f g
      change F.map (f ≫ g).op u = F.map f.op (F.map g.op u)
      rw [op_comp, F.map_comp]
      rfl }
  have zero : (repr.homEquiv (Over.homMk D'.zeroSection D'.zeroSection_toBase :
      Over.mk (𝟙 _) ⟶ Over.mk D'.toBase)).val =
        relPicardPresheaf.unitClass _ _ (Over.mk (𝟙 _)) := by
    let z : SchemeHomOver (𝟙 _) (D.baseChange R').toBase :=
      ⟨_, (D.baseChange R').zeroSection_toBase⟩
    let z₀ : SchemeHomOver (𝟙 _) D.toBase := ⟨_, D.zeroSection_toBase⟩
    let a : SchemeHomOver (𝟙 _ ≫ b) (𝟙 _) :=
      ⟨b, (Category.comp_id _).trans (Category.id_comp _).symm⟩
    have eq : RelativeGroupLaw.pullbackPoints b D.toBase (𝟙 _) z = postComp z₀ a :=
      Subtype.ext (D.baseChange_zeroSection_fst R')
    apply Quotient.sound
    apply (test (𝟙 _) (RigidifiedLineBundle.unit _) z).mpr
    rw [eq]
    exact h.zero.map fun i =>
      (h.poincare.pullbackAlongPullbackAlongIso z₀ a).symm ≪≫
      (Scheme.Modules.pullback (baseChangeSnd c a)).mapIso i ≪≫
      Scheme.Modules.pullbackUnitIso _ ≪≫ (toR_unit_iso c ε R' _).symm
  let rep : RepresentsRelSubPic _ _ cut D' := ⟨repr, zero⟩
  have ident : (Quotient.mk _ rep.poincare : RigidifiedLineBundle.Classes
      (baseChange R c R') (sectionBaseChange R' ε) D'.toBase) = Quotient.mk _ P := by
    change Quotient.mk _ (Quotient.out (F.map (𝟙 (Over.mk D'.toBase)).op u).val) = u.val
    refine (Quotient.out_eq _).trans ?_
    rw [op_id, F.map_id]
    rfl
  exact ⟨rep, Quotient.exact ident⟩

end AlgebraicGeometry.RelPicard

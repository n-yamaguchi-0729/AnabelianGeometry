/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Geometry.Picard.Representability.Designation
public import Nyll.AlgebraicCurves.Geometry.Picard.RelSubPic.Presheaf

/-! # The universal Picard class of a pointed representation -/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits NeronModelInfra Opposite

universe u

namespace AlgebraicGeometry.RelPicard

open GoodReductionJacobian

variable {R : Type u} [CommRing R] {C : Scheme.{u}}

/-- A representation sending the zero section to the trivial class. -/
structure RepresentsRelSubPic (c : C ⟶ Spec (.of R)) (ε : SchemeHomOver (𝟙 (Spec (.of R))) c)
    (P : SubPicCondition c ε) (D : RelativePic0Designation R c) where
  /-- The representing equivalence for the subfunctor. -/
  witness : (relSubPicPresheaf c ε P).RepresentableBy (Over.mk D.toBase)
  /-- The origin classifies the trivial bundle. -/
  atZero : (witness.homEquiv (Over.homMk D.zeroSection D.zeroSection_toBase :
    Over.mk (𝟙 (Spec (.of R))) ⟶ Over.mk D.toBase)).val =
      relPicardPresheaf.unitClass c ε (Over.mk (𝟙 _))

namespace RepresentsRelSubPic

variable {c : C ⟶ Spec (.of R)} {ε : SchemeHomOver (𝟙 (Spec (.of R))) c}
  {P : SubPicCondition c ε} {D : RelativePic0Designation R c}
  (h : RepresentsRelSubPic c ε P D)

/-- A universal rigidified bundle on the representing scheme. -/
def poincare : RigidifiedLineBundle c ε D.toBase :=
  (h.witness.homEquiv (𝟙 (Over.mk D.toBase))).val.out

theorem poincare_mem : P.P D.toBase h.poincare := by
  let u := h.witness.homEquiv (𝟙 (Over.mk D.toBase))
  exact (congrArg (P.onClasses D.toBase) (Quotient.out_eq u.val).symm).mp u.property

/-- Keep the chosen representative in the forward map so its value on any
test scheme computes by ordinary pullback. -/
def pullbackClass (X : Over (Spec (.of R))) (g : X ⟶ Over.mk D.toBase) :
    (relSubPicPresheaf c ε P).obj (op X) :=
  (relSubPicPresheaf c ε P).map g.op ⟨Quotient.mk _ h.poincare, h.poincare_mem⟩

theorem pullbackClass_eq {X : Over (Spec (.of R))} (g : X ⟶ Over.mk D.toBase) :
    h.pullbackClass X g = h.witness.homEquiv g := by
  have unit : (⟨Quotient.mk _ h.poincare, h.poincare_mem⟩ :
      (relSubPicPresheaf c ε P).obj (op (Over.mk D.toBase))) =
      h.witness.homEquiv (𝟙 _) := Subtype.ext (Quotient.out_eq _)
  rw [pullbackClass, unit, ← h.witness.homEquiv_comp, Category.comp_id]

/-- Representation by pullback of the universal bundle. -/
def representableBy : (relSubPicPresheaf c ε P).RepresentableBy (Over.mk D.toBase) where
  homEquiv {X} := Equiv.ofBijective (h.pullbackClass X) (by
    rw [show h.pullbackClass X = ⇑(h.witness.homEquiv (X := X)) from
      funext fun g => h.pullbackClass_eq g]
    exact h.witness.homEquiv.bijective)
  homEquiv_comp f g := by
    change h.pullbackClass _ (f ≫ g) = (relSubPicPresheaf c ε P).map f.op (h.pullbackClass _ g)
    rw [pullbackClass_eq, pullbackClass_eq, h.witness.homEquiv_comp]

theorem zero : Nonempty ((h.poincare.pullbackAlong ⟨D.zeroSection, D.zeroSection_toBase⟩).L ≅
    (RigidifiedLineBundle.unit (c := c) (ε := ε) (𝟙 _)).L) := by
  let z : Over.mk (𝟙 (Spec (.of R))) ⟶ Over.mk D.toBase :=
    Over.homMk D.zeroSection D.zeroSection_toBase
  exact Quotient.exact ((congrArg Subtype.val (h.pullbackClass_eq z)).trans h.atZero)

variable {T : Scheme.{u}} (t : T ⟶ Spec (.of R))

/-- Identify points over a test scheme with classes in the subfunctor. -/
def pointsEquiv : SchemeHomOver t D.toBase ≃ (relSubPicPresheaf c ε P).obj (op (Over.mk t)) :=
  (triangleEquiv t D.toBase).trans h.representableBy.homEquiv

/-- The point classifying a rigidified bundle class. -/
def classifyClass (x : RigidifiedLineBundle.Classes c ε t) (hx : P.onClasses t x) :
    SchemeHomOver t D.toBase :=
  (h.pointsEquiv t).symm ⟨x, hx⟩

/-- The point classifying a rigidified bundle. -/
def classify (M : RigidifiedLineBundle c ε t) (hM : P.P t M) : SchemeHomOver t D.toBase :=
  h.classifyClass t (Quotient.mk _ M) hM

theorem ext_of_iso (g g' : SchemeHomOver t D.toBase)
    (e : Nonempty ((h.poincare.pullbackAlong g).L ≅ (h.poincare.pullbackAlong g').L)) :
    g = g' :=
  (h.pointsEquiv t).injective (Subtype.ext (Quotient.sound e))

variable (M : RigidifiedLineBundle c ε t) (hM : P.P t M)

theorem classify_spec : Nonempty ((h.poincare.pullbackAlong (h.classify t M hM)).L ≅ M.L) :=
  Quotient.exact (congrArg Subtype.val
    ((h.pointsEquiv t).apply_symm_apply ⟨Quotient.mk _ M, hM⟩))

theorem classify_unique (g : SchemeHomOver t D.toBase)
    (hg : Nonempty ((h.poincare.pullbackAlong g).L ≅ M.L)) :
    g = h.classify t M hM :=
  (h.pointsEquiv t).eq_symm_apply.mpr (Subtype.ext (Quotient.sound hg))

include hM in
theorem univ : ∃! g : SchemeHomOver t D.toBase, Nonempty ((h.poincare.pullbackAlong g).L ≅ M.L) :=
  ⟨h.classify t M hM, h.classify_spec t M hM, h.classify_unique t M hM⟩

/-- The universal family of a classified map at any test point. -/
theorem classify_at {U : Scheme.{u}} {u : U ⟶ Spec (.of R)}
    (a : SchemeHomOver u t) :
    Nonempty ((h.poincare.pullbackAlong (postComp (h.classify t M hM) a)).L ≅
      (M.pullbackAlong a).L) := by
  obtain ⟨e⟩ := h.classify_spec t M hM
  exact ⟨(h.poincare.pullbackAlongPullbackAlongIso _ a).symm ≪≫
    (Scheme.Modules.pullback _).mapIso e⟩

theorem classify_poincare :
    h.classify D.toBase h.poincare h.poincare_mem = ⟨𝟙 _, Category.id_comp _⟩ :=
  (h.classify_unique _ _ _ _ ⟨h.poincare.pullbackAlongIdIso⟩).symm

end RepresentsRelSubPic

end AlgebraicGeometry.RelPicard

end

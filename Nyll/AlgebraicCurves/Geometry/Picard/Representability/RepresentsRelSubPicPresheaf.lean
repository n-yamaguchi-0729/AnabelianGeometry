/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Geometry.Picard.Representability.Representation

/-! # Classification of rigidified line-bundle classes -/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits NeronModelInfra Opposite

universe u

namespace AlgebraicGeometry.RelPicard

open GoodReductionJacobian

variable {R : Type u} [CommRing R] {C : Scheme.{u}}

namespace RepresentsRelSubPic

variable {c : C ⟶ Spec (.of R)} {ε : SchemeHomOver (𝟙 (Spec (.of R))) c}
  {P : SubPicCondition c ε} {D : RelativePic0Designation R c}

theorem nonempty_of_representableBy
    (e : (relSubPicPresheaf c ε P).RepresentableBy (Over.mk D.toBase))
    (h0 : (e.homEquiv (Over.homMk D.zeroSection D.zeroSection_toBase :
        Over.mk (𝟙 (Spec (.of R))) ⟶ Over.mk D.toBase)).val =
      relPicardPresheaf.unitClass c ε (Over.mk (𝟙 _))) :
    Nonempty (RepresentsRelSubPic c ε P D) :=
  ⟨⟨e, h0⟩⟩

variable (h : RepresentsRelSubPic c ε P D) {T : Scheme.{u}} (t : T ⟶ Spec (.of R))
  (x : RigidifiedLineBundle.Classes c ε t) (hx : P.onClasses t x)

theorem eq_classifyClass (g : SchemeHomOver t D.toBase)
    (hg : Quotient.mk _ (h.poincare.pullbackAlong g) = x) : g = h.classifyClass t x hx :=
  (h.pointsEquiv t).eq_symm_apply.mpr (Subtype.ext hg)

theorem mk_pullbackAlong_classifyClass :
    Quotient.mk _ (h.poincare.pullbackAlong (h.classifyClass t x hx)) = x :=
  congrArg Subtype.val ((h.pointsEquiv t).apply_symm_apply ⟨x, hx⟩)

end RepresentsRelSubPic

variable {c : C ⟶ Spec (.of R)} {ε : SchemeHomOver (𝟙 (Spec (.of R))) c}
  {P : SubPicCondition c ε} {Y : Scheme.{u}} {p : Y ⟶ Spec (.of R)}
  (e : (relSubPicPresheaf c ε P).RepresentableBy (Over.mk p))

/-- Point the representing scheme at the trivial class. -/
def designationOfRepresentableBy : RelativePic0Designation R c :=
  ⟨Over.mk p, e.homEquiv.symm ⟨_, P.pointed (Over.mk (𝟙 _))⟩⟩

@[simp] theorem designationOfRepresentableBy_P : (designationOfRepresentableBy e).P = Y := rfl

@[simp] theorem designationOfRepresentableBy_toBase :
    (designationOfRepresentableBy e).toBase = p := rfl

theorem homEquiv_zeroSection_designationOfRepresentableBy :
    (e.homEquiv (Over.homMk (designationOfRepresentableBy e).zeroSection
      (designationOfRepresentableBy e).zeroSection_toBase :
        Over.mk (𝟙 (Spec (.of R))) ⟶ Over.mk p)).val =
        relPicardPresheaf.unitClass c ε (Over.mk (𝟙 _)) := by
  let z := (designationOfRepresentableBy e).origin
  exact (congrArg (fun g => (e.homEquiv g).val) (Over.homMk_eta z (Over.w z))).trans
    (congrArg Subtype.val (e.homEquiv.apply_symm_apply ⟨_, P.pointed (Over.mk (𝟙 _))⟩))

/-- The resulting representation with its distinguished origin. -/
def pointedWitness : RepresentsRelSubPic c ε P (designationOfRepresentableBy e) :=
  ⟨e, homEquiv_zeroSection_designationOfRepresentableBy e⟩

theorem RepresentsRelSubPic.nonempty_of_representableBy' :
    Nonempty (RepresentsRelSubPic c ε P (designationOfRepresentableBy e)) :=
  ⟨pointedWitness e⟩

end AlgebraicGeometry.RelPicard

end

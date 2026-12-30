/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Geometry.Picard.RelSubPic.Presheaf

/-! # Testing descent equations on representatives of Picard classes -/

@[expose] public section

open CategoryTheory NeronModelInfra Opposite

universe u

namespace AlgebraicGeometry.RelPicard.SubPicCondition

variable {R : Type u} [CommRing R] {C : Scheme.{u}} {c : C ⟶ Spec (.of R)}
  {ε : SchemeHomOver (𝟙 (Spec (.of R))) c} (P : SubPicCondition c ε)
  {X Y Z : Over (Spec (.of R))}

/-- A section admits a representative satisfying the original condition. -/
theorem section_rep (s : (relSubPicPresheaf c ε P).obj (op X)) :
    ∃ M : RigidifiedLineBundle c ε X.hom, P.P X.hom M ∧ Quotient.mk _ M = s.val := by
  obtain ⟨M, eq⟩ := Quotient.exists_rep s.val
  refine ⟨M, ?_, eq⟩
  exact (congrArg (P.onClasses X.hom) eq).mpr s.property

/-- Two restrictions agree precisely when their representing bundles are isomorphic. -/
theorem restrictions_eq_iff (f : Z ⟶ X) (g : Z ⟶ Y)
    {x : (relSubPicPresheaf c ε P).obj (op X)} {y : (relSubPicPresheaf c ε P).obj (op Y)}
    {M : RigidifiedLineBundle c ε X.hom} {N : RigidifiedLineBundle c ε Y.hom}
    (hx : Quotient.mk _ M = x.val) (hy : Quotient.mk _ N = y.val) :
    (relSubPicPresheaf c ε P).map f.op x = (relSubPicPresheaf c ε P).map g.op y ↔
      Nonempty ((M.pullbackAlong ⟨f.left, Over.w f⟩).L ≅
        (N.pullbackAlong ⟨g.left, Over.w g⟩).L) := by
  have eq : ((relSubPicPresheaf c ε P).map f.op x).val =
      Quotient.mk _ (M.pullbackAlong ⟨f.left, Over.w f⟩) := by
    rw [relSubPicPresheaf_map_coe, ← hx]
    rfl
  have eq' : ((relSubPicPresheaf c ε P).map g.op y).val =
      Quotient.mk _ (N.pullbackAlong ⟨g.left, Over.w g⟩) := by
    rw [relSubPicPresheaf_map_coe, ← hy]
    rfl
  constructor
  · intro h
    exact Quotient.exact (eq.symm.trans ((congrArg Subtype.val h).trans eq'))
  · intro h
    apply Subtype.ext
    rw [eq, eq']
    exact Quotient.sound h

end AlgebraicGeometry.RelPicard.SubPicCondition

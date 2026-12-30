/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.Algebra.Hom
public import Mathlib.Algebra.DualNumber
public import Mathlib.LinearAlgebra.Quotient.Defs
public import Nyll.AlgebraicCurves.Geometry.Deformation.RigKerDualNumber
public import Nyll.AlgebraicCurves.Geometry.Schemes.Cohomology.TwoAffineOpenCoverH1BaseChange
public import Nyll.SchemeTheory.Morphisms.AppLECongr
public import Nyll.SchemeTheory.Modules.Tensor.TensorSections
public import Nyll.JacobianVarieties.Picard.Representability.RepresentsRelSubPicKerPoints

/-! # Deformation classes over the dual numbers -/

@[expose] public section

open CategoryTheory CategoryTheory.Limits NeronModelInfra
open scoped TensorProduct

universe u

namespace AlgebraicGeometry.RelPicard

open Scheme.TwoAffineOpenCover

noncomputable section

section

variable {R : Type u} [CommRing R] (A : Type u) [CommRing A] [Algebra R A]
  {C : Scheme.{u}} (V : C.TwoAffineOpenCover) (c : C ⟶ Spec (.of R))

/-- The ring data on the two charts and their intersection after extension of scalars. -/
abbrev deformationCharts := (V.pullback c A).cover (pullback.snd c (specMap R A))

/-- The chart map induced by extension to the dual numbers. -/
abbrev dualNumberThickening := HomOver.stage V c (IsScalarTower.toAlgHom R A (DualNumber A))

/-- The first-order transition function associated to an overlap section. -/
def oneAddEpsMul (t : (deformationCharts A V c).A01) : (deformationCharts (DualNumber A) V c).A01 :=
  1 + algebraMap (DualNumber A) _ DualNumber.eps * (dualNumberThickening A V c).map01 t

theorem transition_smul (t : (deformationCharts A V c).A01) :
    oneAddEpsMul A V c t = 1 + (DualNumber.eps : DualNumber A) •
      (dualNumberThickening A V c).map01 t := by rw [oneAddEpsMul, Algebra.smul_def]

/-- The product has no term of degree two. -/
theorem transition_add (x y : (deformationCharts A V c).A01) :
    oneAddEpsMul A V c (x+y) = oneAddEpsMul A V c x * oneAddEpsMul A V c y := by
  let e := algebraMap (DualNumber A) (deformationCharts (DualNumber A) V c).A01 DualNumber.eps
  have sq : e * e = 0 := by unfold e; rw [← map_mul, DualNumber.eps_mul_eps, map_zero]
  have law (a b : (deformationCharts (DualNumber A) V c).A01) :
      1 + e * (a+b) = (1 + e*a) * (1 + e*b) := by
    rw [mul_add e, mul_add, mul_one, add_mul, one_mul, mul_mul_mul_comm e a e b,
      sq, zero_mul, add_zero, add_assoc]
  unfold oneAddEpsMul
  rw [map_add]
  exact law _ _

theorem transition_inv (x : (deformationCharts A V c).A01) :
    oneAddEpsMul A V c (-x) * oneAddEpsMul A V c x = 1 := by
  rw [← transition_add, neg_add_cancel, transition_smul, map_zero, smul_zero, add_zero]

end

theorem map01_oneAddEpsMul
    {R S : Type u} [CommRing R] [CommRing S] {C C' : Scheme.{u}}
    {c : C ⟶ Spec (.of R)} {c' : C' ⟶ Spec (.of S)}
    {A B : Type u} [CommRing A] [CommRing B] [Algebra R A] [Algebra S B]
    {𝒱 : C.TwoAffineOpenCover} {𝒲 : C'.TwoAffineOpenCover}
    {g : A →+* B} {gε : DualNumber A →+* DualNumber B}
    (f : HomOver g (𝒱.pullback c A) (pullback.snd c (specMap R A))
      (𝒲.pullback c' B) (pullback.snd c' (specMap S B)))
    (fε : HomOver gε (𝒱.pullback c (DualNumber A)) (pullback.snd c (specMap R (DualNumber A)))
      (𝒲.pullback c' (DualNumber B)) (pullback.snd c' (specMap S (DualNumber B))))
    (hcomm : fε.hom ≫ (dualNumberThickening A 𝒱 c).hom =
      (dualNumberThickening B 𝒲 c').hom ≫ f.hom)
    (hε : gε (DualNumber.eps : DualNumber A) = DualNumber.eps)
    (t : ((𝒱.pullback c A).cover (pullback.snd c (specMap R A))).A01) :
    fε.map01 (oneAddEpsMul A 𝒱 c t) = oneAddEpsMul B 𝒲 c' (f.map01 t) := by
  rw [transition_smul, transition_smul, map_add, map_smulₛₗ, hε]
  have unit : fε.map01 1 = 1 := map_one (fε.hom.appLE _ _ fε.inf_le).hom
  rw [unit]
  apply congrArg (fun z : (deformationCharts (DualNumber B) 𝒲 c').A01 =>
    1 + (DualNumber.eps : DualNumber B) • z)
  let i := dualNumberThickening A 𝒱 c
  let j := dualNumberThickening B 𝒲 c'
  have eq := (fε.hom.appLE_comp_appLE i.hom _ _ _ i.inf_le fε.inf_le).trans
    ((Scheme.Hom.appLE_congr_hom hcomm _ _ _ _).trans
      (j.hom.appLE_comp_appLE f.hom _ _ _ f.inf_le j.inf_le).symm)
  exact ConcreteCategory.congr_hom eq t

section

variable {R : Type u} [CommRing R] {C : Scheme.{u}} (c : C ⟶ Spec (.of R))
  (ε : SchemeHomOver (𝟙 _) c) (A : Type u) [CommRing A] [Algebra R A] (V : C.TwoAffineOpenCover)

/-- First Čech cohomology of the structure sheaf on the deformation charts. -/
abbrev H1StructureSheaf := (deformationCharts A V c).structureSheaf.H1

/-- The change of frame prescribed by a coefficient on the reduced overlap. -/
abbrev transitionEquation (L : (pullback c (specMap R (DualNumber A))).Modules)
    (a : Γ(L, (V.pullback c (DualNumber A)).U0)) (b : Γ(L, (V.pullback c (DualNumber A)).U1))
    (t : (deformationCharts A V c).A01) : Prop :=
  L.presheaf.map (homOfLE inf_le_right).op b =
    (show Γ(pullback c (specMap R (DualNumber A)),
      (V.pullback c (DualNumber A)).U0 ⊓ (V.pullback c (DualNumber A)).U1)
      from oneAddEpsMul A V c t) • L.presheaf.map (homOfLE inf_le_left).op a

/-- Evaluate a function of isomorphism classes on any pair of normalized frames. -/
def IsDeformationClassMap (δ : RigKerDualNumber c ε A → H1StructureSheaf c A V) : Prop :=
  ∀ (M : RigKerDualNumber.Carrier c ε A) (a : Γ(M.val.L, (V.pullback c (DualNumber A)).U0))
    (b : Γ(M.val.L, (V.pullback c (DualNumber A)).U1)) (t : (deformationCharts A V c).A01),
    Scheme.Modules.IsFrameOn a (V.pullback c (DualNumber A)).U0 →
    Scheme.Modules.IsFrameOn b (V.pullback c (DualNumber A)).U1 →
    transitionEquation c A V M.val.L a b t →
    δ (Quotient.mk _ M) = Submodule.Quotient.mk t

end

end

end AlgebraicGeometry.RelPicard

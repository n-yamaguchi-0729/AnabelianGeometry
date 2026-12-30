/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.DualNumber
public import Mathlib.Algebra.TrivSqZeroExt.Basic
public import Mathlib.Algebra.Algebra.Hom
public import Mathlib.Algebra.Algebra.Tower
public import Mathlib.AlgebraicGeometry.Scheme
public import Mathlib.AlgebraicGeometry.Spec
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.CategoryTheory.ConcreteCategory.Basic
public import Nyll.JacobianVarieties.Picard.Deformation.PicDualNumberDeformationClassSpec
public import Nyll.SchemeTheory.Modules.Functoriality.PullbackLocalSection
public import Nyll.JacobianVarieties.Picard.Deformation.RigKerDualNumberIsFrameOnMapEqOneAddEpsMulSmul
public import Nyll.AlgebraicCurves.Geometry.Schemes.Cohomology.TwoAffineCoverIsFrameOnPullbackStage

/-! Naturality of the deformation class. -/

@[expose] public section

open CategoryTheory CategoryTheory.Limits NeronModelInfra
open scoped TensorProduct

universe u

namespace AlgebraicGeometry.RelPicard

open Scheme.TwoAffineOpenCover

/-- Linear maps respect gluing equations on arbitrary pairs of opens. -/
theorem map_overlap_equation {X : Scheme.{u}} {U V : X.Opens}
    {L N : X.Modules} (i : L ⟶ N) {a : Γ(L, U)} {b : Γ(L, V)} {x : Γ(X, U ⊓ V)}
    (h : L.presheaf.map (homOfLE inf_le_right).op b =
      x • L.presheaf.map (homOfLE inf_le_left).op a) :
    N.presheaf.map (homOfLE inf_le_right).op (i.app V b) =
      x • N.presheaf.map (homOfLE inf_le_left).op (i.app U a) := by
  have nat {W T : X.Opens} (j : W ⟶ T) (s : Γ(L, T)) :
      i.app W (L.presheaf.map j.op s) = N.presheaf.map j.op (i.app T s) :=
    PresheafOfModules.naturality_apply i.val j.op s
  rw [← nat, ← nat, h, Scheme.Modules.Hom.app_smul]

/-- A lift of a map of two-chart covers which preserves ε transports the class of
any deformation. The comparison of line bundles need not specify a rigidification. -/
theorem IsDeformationClassMap.pullAlong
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
    {ε : SchemeHomOver (𝟙 _) c} {ε' : SchemeHomOver (𝟙 _) c'}
    {δ : RigKerDualNumber c ε A → H1StructureSheaf c A 𝒱}
    {δ' : RigKerDualNumber c' ε' B → H1StructureSheaf c' B 𝒲}
    (hδ : IsDeformationClassMap c ε A 𝒱 δ) (hδ' : IsDeformationClassMap c' ε' B 𝒲 δ')
    (M : RigKerDualNumber.Carrier c ε A) (N : RigKerDualNumber.Carrier c' ε' B)
    (i : (Scheme.Modules.pullback fε.hom).obj M.val.L ≅ N.val.L) :
    δ' (Quotient.mk _ N) = f.H1map (δ (Quotient.mk _ M)) := by
  obtain ⟨a, b, x, ha, hb, glue⟩ :=
    RigKerDualNumber.exists_isFrameOn_and_map_eq_oneAddEpsMul_smul c ε A 𝒱 M
  obtain ⟨u, v, hu, hv, eq⟩ := fε.exists_isFrameOn_pullback_of_map_eq_smul M.val.L a b ha hb _ glue
  rw [map01_oneAddEpsMul f fε hcomm hε] at eq
  rw [hδ M a b x ha hb glue, f.H1map_mk]
  exact hδ' N _ _ _ (hu.map_iso i) (hv.map_iso i) (map_overlap_equation i.hom eq)

theorem IsDeformationClassMap.natural
    {R : Type u} [CommRing R] {C : Scheme.{u}} {c : C ⟶ Spec (.of R)} {ε : SchemeHomOver (𝟙 (Spec
      (.of R))) c}
    {A B : Type u} [CommRing A] [Algebra R A] [CommRing B] [Algebra R B] {𝒱 : C.TwoAffineOpenCover}
    {δA : RigKerDualNumber c ε A → H1StructureSheaf c A 𝒱} (hδA : IsDeformationClassMap c ε A 𝒱 δA)
    {δB : RigKerDualNumber c ε B → H1StructureSheaf c B 𝒱} (hδB : IsDeformationClassMap c ε B 𝒱 δB)
    (g : A →ₐ[R] B) (M : RigKerDualNumber.Carrier c ε A) (N : RigKerDualNumber.Carrier c ε B)
    (hMN : Nonempty ((M.val.pullbackAlong (LFP.stageHom R
        (DualNumber.lift ⟨((IsScalarTower.toAlgHom R B (DualNumber B)).comp g, DualNumber.eps),
          DualNumber.eps_mul_eps, fun _ => Commute.all _ _⟩))).L ≅ N.val.L)) :
    δB (Quotient.mk _ N) = 𝒱.H1stageMap c g (δA (Quotient.mk _ M)) := by
  let k : DualNumber A →ₐ[R] DualNumber B :=
    DualNumber.lift ⟨((IsScalarTower.toAlgHom R B (DualNumber B)).comp g, DualNumber.eps),
      DualNumber.eps_mul_eps, fun _ => Commute.all _ _⟩
  refine IsDeformationClassMap.pullAlong (HomOver.stage 𝒱 c g) (HomOver.stage 𝒱 c k)
    ?_ (DualNumber.lift_apply_eps _) hδA hδB M N hMN.some
  unfold dualNumberThickening
  rw [stage_composite, stage_composite]
  apply congrArg (fun l : A →ₐ[R] DualNumber B => (HomOver.stage 𝒱 c l).hom)
  refine AlgHom.ext fun a => ?_
  change k (TrivSqZeroExt.inl a) = ((IsScalarTower.toAlgHom R B (DualNumber B)).comp g) a
  simp only [k, DualNumber.lift_apply_inl]

end AlgebraicGeometry.RelPicard

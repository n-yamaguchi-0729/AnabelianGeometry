/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Geometry.Picard.BaseChange.PicardRepresentabilityBaseChange
public import Nyll.JacobianVarieties.Picard.Poincare.PoincarePullbackIsoLineBundleTensorIdealModule
public import Nyll.AlgebraicCurves.Geometry.Picard.BaseChange.RelativePic0DesignationBaseChange
public import Nyll.AlgebraicCurves.Geometry.Picard.Representability.Representation
public import Nyll.AlgebraicCurves.Geometry.Picard.Functor.Functor
public import Nyll.AlgebraicCurves.Geometry.Picard.AlgebraicEquivalence.AlgEquivZeroCut
public import Nyll.AlgebraicCurves.Geometry.Picard.RelSubPic.BaseChange
public import Nyll.AlgebraicCurves.Geometry.Curves.SmoothProperCurveBase
public import Nyll.SchemeTheory.CategoryTheory.SchemeHomOver
public import Nyll.AlgebraicCurves.RelativeDivisors.PointSums.RelEffCartierDivOfPoint
public import Nyll.AlgebraicCurves.RelativeDivisors.LineBundles.InvertibleI
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.IdealSheafModule
public import Nyll.SchemeTheory.Modules.Tensor.PullbackMonoidal
public import Nyll.AlgebraicCurves.Geometry.Picard.RelSubPic.Presheaf
public import Nyll.AlgebraicCurves.Geometry.Deformation.RigKerDualNumberBaseTransport
import Nyll.AlgebraicCurves.Geometry.Schemes.BaseChange.HomPullbackKerPowInvModuleIso

/-!
# Point classes of Abel–Jacobi maps from commutative ring bases

The literal pullback lift retains its point-minus-basepoint formula in the
base-changed Picard representation. The Poincaré comparison is supplied by
`exists_representsRelSubPic_baseChange`. Pullback associativity supplies its
comparison on each test point; the iterated-pullback isomorphism identifies
the two graph ideals. The test field and its map to the extended base are
arbitrary, so different embeddings can use their actual spectrum maps.
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open AlgebraicGeometry AlgebraicGeometry.SmoothProperCurve
open NeronModelInfra GoodReductionJacobian

namespace AlgebraicGeometry.RelPicard

open BaseChange
open AlgebraicCurves.Geometry.Schemes.Proofs
open Scheme_Hom_nonempty_pullback_ker_pow_invModule_iso_of_isIso.AlgebraicGeometry.BCKerGlue

/-- The literal base change of an Abel–Jacobi morphism classifies point-minus-
basepoint bundles in the native base-changed Picard representation. The
point-class input is supplied by the joint Abel–Jacobi construction. -/
theorem abelJacobi_point_class_baseChange_of_commRing
    (K : Type u) [CommRing K] {C : Scheme.{u}}
    (c : C ⟶ Spec (CommRingCat.of K)) [IsSeparated c]
    [SmoothOfRelativeDimension 1 c]
    (ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of K))) c)
    (D : RelativePic0Designation K c)
    (hD : RepresentsRelSubPic c ε (algEquivZeroCut c ε) D)
    (aj : SchemeHomOver c D.toBase)
    (hclass : ∀ (F : Type u) [Field F]
      (s : Spec (CommRingCat.of F) ⟶ Spec (CommRingCat.of K))
      (x : SchemeHomOver s c),
      Nonempty ((hD.poincare.pullbackAlong
        ⟨x.val ≫ aj.val, (Category.assoc _ _ _).trans
          ((congrArg (x.val ≫ ·) aj.property).trans x.property)⟩).L ≅
        (RelEffCartierDiv.ofPoint c x.val x.property).lineBundle ⊗
          (RelEffCartierDiv.ofPoint c (s ≫ ε.val)
            ((Category.assoc _ _ _).trans
              ((congrArg (s ≫ ·) ε.property).trans (Category.comp_id s)))).idealModule))
    (L : Type u) [Field L] [Algebra K L]
    (hDL : RepresentsRelSubPic (baseChange K c L) (sectionBaseChange L ε)
      (algEquivZeroCut (baseChange K c L) (sectionBaseChange L ε)) (D.baseChange L))
    (hPL : Nonempty (hDL.poincare.L ≅ (ofR c ε L
      (hD.poincare.pullbackAlong
        ⟨pullback.fst D.toBase (specMap K L), pullback.condition⟩)).L)) :
    let ajL : SchemeHomOver (baseChange K c L) (D.baseChange L).toBase :=
      ⟨pullback.lift (pullback.fst c (specMap K L) ≫ aj.val)
        (pullback.snd c (specMap K L))
        (by rw [Category.assoc, aj.property, pullback.condition]),
        pullback.lift_snd _ _ _⟩
    ∀ (F : Type u) [Field F]
      (t : Spec (CommRingCat.of F) ⟶ Spec (CommRingCat.of L))
      (x : SchemeHomOver t (baseChange K c L)),
      Nonempty ((hDL.poincare.pullbackAlong
        ⟨x.val ≫ ajL.val, (Category.assoc _ _ _).trans
          ((congrArg (x.val ≫ ·) ajL.property).trans x.property)⟩).L ≅
        (RelEffCartierDiv.ofPoint (baseChange K c L) x.val x.property).lineBundle ⊗
          (RelEffCartierDiv.ofPoint (baseChange K c L)
            (t ≫ (sectionBaseChange L ε).val)
            ((Category.assoc _ _ _).trans
              ((congrArg (t ≫ ·) (sectionBaseChange L ε).property).trans
                (Category.comp_id t)))).idealModule) := by
  intro ajL F _ t x
  let α : SchemeHomOver ((D.baseChange L).toBase ≫ specMap K L) D.toBase :=
    ⟨pullback.fst D.toBase (specMap K L), pullback.condition⟩
  let xaj : SchemeHomOver t (D.baseChange L).toBase :=
    ⟨x.val ≫ ajL.val, by rw [Category.assoc, ajL.property, x.property]⟩
  let x₀ : SchemeHomOver (t ≫ specMap K L) c :=
    ⟨x.val ≫ pullback.fst c (specMap K L), by
      rw [Category.assoc, pullback.condition, ← Category.assoc, x.property]⟩
  let g : SchemeHomOver (t ≫ specMap K L) D.toBase :=
    ⟨x₀.val ≫ aj.val, by rw [Category.assoc, aj.property, x₀.property]⟩
  have hcomp : (postComp α (overR L xaj)).val = g.val := by
    change (x.val ≫ ajL.val) ≫ pullback.fst D.toBase (specMap K L) =
      (x.val ≫ pullback.fst c (specMap K L)) ≫ aj.val
    have hap : ajL.val ≫ pullback.fst D.toBase (specMap K L) =
        pullback.fst c (specMap K L) ≫ aj.val := by
      dsimp only [ajL]
      exact pullback.lift_fst _ _ _
    exact (Category.assoc x.val ajL.val _).trans
      ((congrArg (x.val ≫ ·) hap).trans (Category.assoc _ _ _).symm)
  obtain ⟨ePL⟩ := hPL
  have eP : (toR c ε L (hDL.poincare.pullbackAlong xaj)).L ≅
      (hD.poincare.pullbackAlong g).L :=
    (toR_pullbackAlong_iso c ε L xaj hDL.poincare).symm ≪≫
      (Scheme.Modules.pullback (baseChangeSnd c (overR L xaj))).mapIso
        ((Scheme.Modules.pullback (κ c L (D.baseChange L).toBase).inv).mapIso ePL ≪≫
          toR_ofR_iso c ε L (hD.poincare.pullbackAlong α)) ≪≫
      hD.poincare.pullbackAlongPullbackAlongIso α (overR L xaj) ≪≫
      hD.poincare.pullbackAlong_congr_hom _ _ hcomp
  have eNative : (hDL.poincare.pullbackAlong xaj).L ≅
      (Scheme.Modules.pullback (κ c L t).hom).obj
        (hD.poincare.pullbackAlong g).L :=
    (ofR_toR_iso c ε L (hDL.poincare.pullbackAlong xaj)).symm ≪≫
      (Scheme.Modules.pullback (κ c L t).hom).mapIso eP
  let z : SchemeHomOver t (baseChange K c L) :=
    ⟨t ≫ (sectionBaseChange L ε).val, by
      rw [Category.assoc, (sectionBaseChange L ε).property, Category.comp_id]⟩
  let z₀ : SchemeHomOver (t ≫ specMap K L) c :=
    ⟨(t ≫ specMap K L) ≫ ε.val, by rw [Category.assoc, ε.property, Category.comp_id]⟩
  have hxgraph : graphOver (baseChange K c L) x.val x.property ≫ (κ c L t).hom =
      graphOver c x₀.val x₀.property := by
    apply pullback.hom_ext
    · rw [Category.assoc, κ_hom_fst, graphOver_fst_assoc, graphOver_fst]
    · rw [Category.assoc, κ_hom_snd, graphOver_snd, graphOver_snd]
  have hzgraph : graphOver (baseChange K c L) z.val z.property ≫ (κ c L t).hom =
      graphOver c z₀.val z₀.property := by
    apply pullback.hom_ext
    · rw [Category.assoc, κ_hom_fst, graphOver_fst_assoc, graphOver_fst]
      change (t ≫ (sectionBaseChange L ε).val) ≫ pullback.fst c (specMap K L) =
        (t ≫ specMap K L) ≫ ε.val
      rw [Category.assoc, sectionBaseChange_coe_fst, Category.assoc]
    · rw [Category.assoc, κ_hom_snd, graphOver_snd, graphOver_snd]
  have hxI : (RelEffCartierDiv.ofPoint c x₀.val x₀.property).I.comap (κ c L t).hom =
      (RelEffCartierDiv.ofPoint (baseChange K c L) x.val x.property).I := by
    change (graphOver c x₀.val x₀.property).ker.comap _ =
      (graphOver (baseChange K c L) x.val x.property).ker
    exact ker_comap_eq_ker _ _ _ hxgraph
  have hzI : (RelEffCartierDiv.ofPoint c z₀.val z₀.property).I.comap (κ c L t).hom =
      (RelEffCartierDiv.ofPoint (baseChange K c L) z.val z.property).I := by
    change (graphOver c z₀.val z₀.property).ker.comap _ =
      (graphOver (baseChange K c L) z.val z.property).ker
    exact ker_comap_eq_ker _ _ _ hzgraph
  have hx := RelEffCartierDiv.isInvertible_I (RelEffCartierDiv.ofPoint c x₀.val x₀.property)
  have hz := RelEffCartierDiv.isInvertible_I (RelEffCartierDiv.ofPoint c z₀.val z₀.property)
  obtain ⟨ex⟩ := hx.nonempty_pullback_invModule_iso (κ c L t).hom
    (by rw [hxI]; exact RelEffCartierDiv.isInvertible_I _)
  have cmp := hz.isIso_pullbackModuleComparison (κ c L t).hom
    (by rw [hzI]; exact RelEffCartierDiv.isInvertible_I _)
  have ez := @asIso _ _ _ _ _ cmp
  rw [hxI] at ex
  rw [hzI] at ez
  let eDiv := Scheme.Modules.pullbackTensorObjIso (κ c L t).hom _ _ ≪≫ tensorIso ex ez
  obtain ⟨eClass⟩ := hclass F (t ≫ specMap K L) x₀
  exact ⟨eNative ≪≫ (Scheme.Modules.pullback (κ c L t).hom).mapIso eClass ≪≫ eDiv⟩

end AlgebraicGeometry.RelPicard

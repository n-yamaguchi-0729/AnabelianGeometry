/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JacobianVarieties.Albanese.AbelJacobiMorphismDetectionField
public import Nyll.JacobianVarieties.Albanese.AbelJacobiPointClassUnique
public import Nyll.SchemeTheory.BaseChange.SchemeHomOver
public import Nyll.SchemeTheory.GroupSchemes.RelativeGroupLaw.BaseChange
public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import Mathlib.RingTheory.Etale.Field
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Nyll.JacobianVarieties.Picard.AbelJacobi.AbelJacobiPointClassBaseChange
public import Nyll.AlgebraicCurves.Geometry.Picard.BaseChange.PicardRepresentabilityBaseChange
public import Nyll.AlgebraicCurves.Geometry.Picard.BaseChange.RelativePic0DesignationBaseChange
public import Nyll.AlgebraicCurves.Geometry.Picard.Representability.Designation
public import Nyll.AlgebraicCurves.Geometry.Picard.Representability.Representation
public import Nyll.AlgebraicCurves.Geometry.Picard.AlgebraicEquivalence.AlgEquivZeroCut
public import Nyll.SchemeTheory.GroupSchemes.RelativeGroupLaw.Basic
public import Nyll.SchemeTheory.CategoryTheory.SchemeHomOver
public import Nyll.AbelianVarieties.Basic
public import Nyll.AlgebraicCurves.Geometry.Curves.SmoothProperCurveBase
public import Nyll.AlgebraicCurves.Geometry.Schemes.Points.SchemeHomOverExtAlgebraicClosurePoint
public import StacksFrontier.RingTheory.Smooth.GeometricallyReducedFibres
public import Nyll.AlgebraicCurves.RelativeDivisors.PointSums.RelEffCartierDivOfPoint
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.IdealSheafModule
public import Nyll.SchemeTheory.Modules.Tensor.Monoidal
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.CategoryTheory.EffectiveEpi.Basic
public import Mathlib.Algebra.Module.FinitePresentation
public import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
public import Mathlib.RingTheory.RingHom.Etale
public import Mathlib.RingTheory.RingHom.FaithfullyFlat
public import Mathlib.RingTheory.RingHom.Finite

/-!
# Descent of an actual Albanese factorization

The factorization over a finite separable extension descends along its finite
faithfully flat spectrum map. Equality on the overlap follows from actual
geometric point classes and uniqueness among all scheme morphisms.
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open NeronModelInfra GoodReductionJacobian

namespace JacobianVarieties.Albanese.SeparableDescent

variable {S S' T C P B : Scheme.{u}}
  (s : S' ⟶ S) (t : T ⟶ S) (v : T ⟶ S') (hv : v ≫ s = t)
  (p : P ⟶ S) (b : B ⟶ S)

private def scalarLeg : pullback p t ⟶ pullback p s :=
  pullback.lift (pullback.fst p t) (pullback.snd p t ≫ v)
    (by rw [Category.assoc, hv, pullback.condition])

private def factorAt
    (ψ : SchemeHomOver (pullback.snd p s) (pullback.snd b s)) :
    SchemeHomOver (pullback.snd p t) (pullback.snd b t) :=
  ⟨pullback.lift (scalarLeg s t v hv p ≫ ψ.val ≫ pullback.fst b s)
    (pullback.snd p t) (by
      rw [Category.assoc, Category.assoc, pullback.condition,
        ← Category.assoc ψ.val, ψ.property, ← Category.assoc,
        scalarLeg, pullback.lift_snd, Category.assoc, hv]),
    pullback.lift_snd _ _ _⟩

private theorem scalarLeg_natural (c : C ⟶ S) (a : SchemeHomOver c p) :
    (fibreRestrictAlong t p c a).val ≫ scalarLeg s t v hv p =
      scalarLeg s t v hv c ≫ (fibreRestrictAlong s p c a).val := by
  apply pullback.hom_ext
  · simp only [Category.assoc, scalarLeg, pullback.lift_fst,
      fibreRestrictAlong_coe_comp_fst, pullback.lift_fst_assoc]
  · simp only [Category.assoc, scalarLeg, pullback.lift_snd,
      fibreRestrictAlong_coe_comp_snd]
    rw [← Category.assoc, fibreRestrictAlong_coe_comp_snd]

private theorem factorAt_comp (c : C ⟶ S) (a : SchemeHomOver c p)
    (q : SchemeHomOver c b)
    (ψ : SchemeHomOver (pullback.snd p s) (pullback.snd b s))
    (hψ : (fibreRestrictAlong s p c a).val ≫ ψ.val = (fibreRestrictAlong s b c q).val) :
    (fibreRestrictAlong t p c a).val ≫ (factorAt s t v hv p b ψ).val =
      (fibreRestrictAlong t b c q).val := by
  apply pullback.hom_ext
  · rw [Category.assoc, factorAt, pullback.lift_fst,
      ← Category.assoc, scalarLeg_natural s t v hv p c a,
      Category.assoc, ← Category.assoc (fibreRestrictAlong s p c a).val, hψ,
      fibreRestrictAlong_coe_comp_fst, ← Category.assoc]
    rw [scalarLeg, pullback.lift_fst, fibreRestrictAlong_coe_comp_fst]
  · rw [Category.assoc, (factorAt s t v hv p b ψ).property,
      fibreRestrictAlong_coe_comp_snd, fibreRestrictAlong_coe_comp_snd]

end JacobianVarieties.Albanese.SeparableDescent

open AlgebraicGeometry.SmoothProperCurve

namespace JacobianVarieties.Albanese

private theorem pointed_fibreRestrictAlong
    {K L : Type u} [Field K] [Field L] [Algebra K L] {C B : Scheme.{u}}
    (c : C ⟶ Spec (CommRingCat.of K)) (b : B ⟶ Spec (CommRingCat.of K))
    (ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of K))) c)
    (G : RelativeGroupLaw K b) (q : SchemeHomOver c b)
    (hq : NeronModelInfra.schemeHomOverComp ε q = G.one (𝟙 _)) :
    NeronModelInfra.schemeHomOverComp (sectionBaseChange L ε)
      (fibreRestrictAlong (specMap K L) b c q) =
        (G.baseChange (specMap K L)).one (𝟙 _) := by
  apply (RelativeGroupLaw.baseChangePointEquiv (specMap K L) (𝟙 _)).injective
  change RelativeGroupLaw.baseChangePointToBase (specMap K L) _ =
    RelativeGroupLaw.baseChangePointToBase (specMap K L) _
  rw [RelativeGroupLaw.baseChangePointToBase_comp_fibreRestrictAlong,
    RelativeGroupLaw.baseChangePointToBase_one]
  apply Subtype.ext
  change ((sectionBaseChange L ε).val ≫ pullback.fst c (specMap K L)) ≫ q.val = _
  have hq' : ε.val ≫ q.val = (G.one (𝟙 _)).val := congrArg Subtype.val hq
  rw [sectionBaseChange_coe_fst, Category.assoc, hq']
  exact congrArg Subtype.val
    (G.one_natural (𝟙 _) (𝟙 _ ≫ specMap K L) (specMap K L)
      ((Category.comp_id _).trans (Category.id_comp _).symm))

end JacobianVarieties.Albanese

open CategoryTheory.MonoidalCategory AlgebraicGeometry.RelPicard
open AlgebraicCurves.Geometry.Schemes.Proofs
open SchemeHomOver_ext_of_forall_algebraicClosure_point_of_isReduced_of_flat

namespace JacobianVarieties.Albanese

open SeparableDescent
open RigKerGeomPoints renaming ext_of_forall_geometric_point → geometricHomExt in
/-- A factorization obtained over an actual finite separable extension descends
to the ground field. Compatibility on the overlap is proved from the actual
geometric point classes and Abel--Jacobi uniqueness. -/
theorem exists_factorization_of_finite_separable_baseChange
    (K : Type u) [Field K] {C : Scheme.{u}}
    (c : C ⟶ Spec (CommRingCat.of K)) [IsProper c]
    [SmoothOfRelativeDimension 1 c] [GeometricallyIntegral c]
    (ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of K))) c)
    (D : RelativePic0Designation K c) [Smooth D.toBase] [IsProper D.toBase]
    [GeometricallyConnected D.toBase]
    (hD : RepresentsRelSubPic c ε (algEquivZeroCut c ε) D)
    (aj : SchemeHomOver c D.toBase)
    (hclass : ∀ (F : Type u) [Field F]
      (t : Spec (CommRingCat.of F) ⟶ Spec (CommRingCat.of K))
      (x : SchemeHomOver t c),
      Nonempty ((hD.poincare.pullbackAlong
        ⟨x.val ≫ aj.val, (Category.assoc _ _ _).trans
          ((congrArg (x.val ≫ ·) aj.property).trans x.property)⟩).L ≅
        (RelEffCartierDiv.ofPoint c x.val x.property).lineBundle ⊗
          (RelEffCartierDiv.ofPoint c (t ≫ ε.val)
            ((Category.assoc _ _ _).trans
              ((congrArg (t ≫ ·) ε.property).trans (Category.comp_id t)))).idealModule))
    {B : Scheme.{u}} (b : B ⟶ Spec (CommRingCat.of K)) [Smooth b] [IsProper b]
    [GeometricallyIntegral b] (G : RelativeGroupLaw K b) (q : SchemeHomOver c b)
    (hq : NeronModelInfra.schemeHomOverComp ε q = G.one (𝟙 _))
    (L : Type u) [Field L] [Algebra K L] [Module.Finite K L]
    [Algebra.IsSeparable K L]
    (ψ : SchemeHomOver (D.baseChange L).toBase (pullback.snd b (specMap K L)))
    (hψ : (fibreRestrictAlong (specMap K L) D.toBase c aj).val ≫ ψ.val =
      (fibreRestrictAlong (specMap K L) b c q).val) :
    ∃ φ : SchemeHomOver D.toBase b, aj.val ≫ φ.val = q.val := by
  let s := specMap K L
  let p := pullback.fst D.toBase s
  let e : pullback D.toBase s ⟶ B := ψ.val ≫ pullback.fst b s
  have heb : e ≫ b = p ≫ D.toBase := by
    change (ψ.val ≫ pullback.fst b s) ≫ b = _
    rw [Category.assoc, pullback.condition, ← Category.assoc, ψ.property]
    exact pullback.condition.symm
  have : Algebra.FormallyEtale K L := Algebra.FormallyEtale.of_isSeparable K L
  have : Module.FinitePresentation K L := Module.finitePresentation_of_finite K L
  have : Algebra.Etale K L := { }
  have : Etale s := (HasRingHomProperty.Spec_iff (P := @Etale)).mpr
    (RingHom.etale_algebraMap.mpr inferInstance)
  have hsurj : Surjective s :=
    ((flat_and_surjective_SpecMap_iff (CommRingCat.ofHom (algebraMap K L))).mpr
      (RingHom.faithfullyFlat_algebraMap_iff.mpr
        (inferInstanceAs (Module.FaithfullyFlat K L)))).2
  have : IsFinite s := (IsFinite.SpecMap_iff (CommRingCat.ofHom (algebraMap K L))).mpr
    (RingHom.finite_algebraMap.mpr (inferInstanceAs (Module.Finite K L)))
  let w : pullback p p ⟶ Spec (CommRingCat.of K) :=
    pullback.fst p p ≫ p ≫ D.toBase
  have : Smooth w := inferInstance
  have : IsReduced (pullback p p) := isReduced_of_smooth_of_isAffine w
  let Ω := AlgebraicClosure K
  let t := specMap K Ω
  let cΩ := SmoothProperCurve.baseChange K c Ω
  let bΩ := pullback.snd b t
  let qΩ : SchemeHomOver cΩ bΩ := fibreRestrictAlong t b c q
  let GΩ : RelativeGroupLaw Ω bΩ := G.baseChange t
  let ajΩ : SchemeHomOver cΩ (D.baseChange Ω).toBase :=
    fibreRestrictAlong t D.toBase c aj
  obtain ⟨hDΩ, hPΩ⟩ := exists_representsRelSubPic_baseChange K c ε D hD Ω
  have : Smooth (D.baseChange Ω).toBase := inferInstanceAs (Smooth (pullback.snd D.toBase t))
  have : IsProper (D.baseChange Ω).toBase := inferInstanceAs (IsProper (pullback.snd D.toBase t))
  have : GeometricallyConnected (D.baseChange Ω).toBase :=
    inferInstanceAs (GeometricallyConnected (pullback.snd D.toBase t))
  obtain ⟨_, aΩ, _, _, _, hclassΩ, huniqΩ⟩ :=
    exists_abelJacobi_detects_pointed_factorizations_of_field Ω cΩ
      (sectionBaseChange Ω ε) (D.baseChange Ω) hDΩ inferInstance inferInstance inferInstance
  have hnative := abelJacobi_point_class_baseChange K c ε D hD aj hclass Ω hDΩ hPΩ
  have haΩ : aΩ = ajΩ := abelJacobi_eq_of_geometric_point_class Ω cΩ
    (sectionBaseChange Ω ε) (D.baseChange Ω) hDΩ Ω aΩ ajΩ
    (hclassΩ Ω _) (hnative Ω _)
  have : GeometricallyConnected bΩ := GeometricallyIrreducible.geometricallyConnected bΩ
  let hBΩ : AbelianSchemePropertyBundle Ω bΩ :=
    ⟨⟨inferInstance, inferInstance, bΩ.isConnected_preimage_singleton⟩, ⟨GΩ⟩⟩
  have hqΩ : NeronModelInfra.schemeHomOverComp (sectionBaseChange Ω ε) qΩ = GΩ.one (𝟙 _) :=
    pointed_fibreRestrictAlong c b ε G q hq
  have hpair : pullback.fst p p ≫ e = pullback.snd p p ≫ e := by
    apply geometricHomExt (R := K) (L := Ω) (algebraMap K Ω).injective w b
      (pullback.fst p p ≫ e) (pullback.snd p p ≫ e)
      (by rw [Category.assoc, heb])
      (by rw [Category.assoc, heb, ← Category.assoc, ← pullback.condition]; rfl)
    intro z hz
    let x : Spec (CommRingCat.of Ω) ⟶ D.P := z ≫ pullback.fst p p ≫ p
    let v₁ : Spec (CommRingCat.of Ω) ⟶ Spec (CommRingCat.of L) :=
      z ≫ pullback.fst p p ≫ pullback.snd D.toBase s
    let v₂ : Spec (CommRingCat.of Ω) ⟶ Spec (CommRingCat.of L) :=
      z ≫ pullback.snd p p ≫ pullback.snd D.toBase s
    have hx : x ≫ D.toBase = t := by
      simpa only [x, w, Category.assoc] using hz
    have hv₁ : v₁ ≫ s = t := by
      rw [Category.assoc, Category.assoc, ← pullback.condition]
      exact hx
    have hv₂ : v₂ ≫ s = t := by
      rw [Category.assoc, Category.assoc, ← pullback.condition,
        ← Category.assoc (pullback.snd p p), ← pullback.condition]
      exact hx
    let f₁ := factorAt s t v₁ hv₁ D.toBase b ψ
    let f₂ := factorAt s t v₂ hv₂ D.toBase b ψ
    have hf₁ : aΩ.val ≫ f₁.val = qΩ.val := by
      rw [haΩ]
      exact factorAt_comp s t v₁ hv₁ D.toBase b c aj q ψ hψ
    have hf₂ : aΩ.val ≫ f₂.val = qΩ.val := by
      rw [haΩ]
      exact factorAt_comp s t v₂ hv₂ D.toBase b c aj q ψ hψ
    have hf : f₁ = f₂ := huniqΩ (pullback b t) bΩ GΩ hBΩ qΩ hqΩ f₁ f₂ hf₁ hf₂
    let zΩ : Spec (CommRingCat.of Ω) ⟶ (D.baseChange Ω).P :=
      pullback.lift x (𝟙 _) (hx.trans (Category.id_comp t).symm)
    have hzΩfst : zΩ ≫ pullback.fst D.toBase t = x :=
      pullback.lift_fst _ _ _
    have hzΩsnd : zΩ ≫ pullback.snd D.toBase t = 𝟙 _ :=
      pullback.lift_snd _ _ _
    have hz₁ : zΩ ≫ scalarLeg s t v₁ hv₁ D.toBase = z ≫ pullback.fst p p := by
      apply pullback.hom_ext
      · erw [Category.assoc, scalarLeg, pullback.lift_fst, hzΩfst]
        rfl
      · erw [Category.assoc, scalarLeg, pullback.lift_snd,
          ← Category.assoc, hzΩsnd, Category.id_comp]
    have hz₂ : zΩ ≫ scalarLeg s t v₂ hv₂ D.toBase = z ≫ pullback.snd p p := by
      apply pullback.hom_ext
      · erw [Category.assoc, scalarLeg, pullback.lift_fst, hzΩfst]
        exact congrArg (z ≫ ·) pullback.condition
      · erw [Category.assoc, scalarLeg, pullback.lift_snd,
          ← Category.assoc, hzΩsnd, Category.id_comp]
    have hh := congrArg (fun f : SchemeHomOver (D.baseChange Ω).toBase bΩ =>
      zΩ ≫ f.val ≫ pullback.fst b t) hf
    change zΩ ≫ (factorAt s t v₁ hv₁ D.toBase b ψ).val ≫ pullback.fst b t =
      zΩ ≫ (factorAt s t v₂ hv₂ D.toBase b ψ).val ≫ pullback.fst b t at hh
    simp only [factorAt] at hh
    erw [pullback.lift_fst, pullback.lift_fst, ← Category.assoc zΩ, hz₁, ← Category.assoc zΩ,
      hz₂] at hh
    simpa only [Category.assoc, e] using hh
  have hequal : ∀ {X : Scheme.{u}} (v₁ v₂ : X ⟶ pullback D.toBase s),
      v₁ ≫ p = v₂ ≫ p → v₁ ≫ e = v₂ ≫ e := by
    intro X v₁ v₂ hv
    have hh := congrArg (pullback.lift v₁ v₂ hv ≫ ·) hpair
    simpa only [pullback.lift_fst_assoc, pullback.lift_snd_assoc] using hh
  let φ : D.P ⟶ B := EffectiveEpi.desc p e hequal
  have hφ : p ≫ φ = e := EffectiveEpi.fac p e hequal
  have hφb : φ ≫ b = D.toBase := by
    apply (cancel_epi p).mp
    rw [← Category.assoc, hφ, heb]
  refine ⟨⟨φ, hφb⟩, ?_⟩
  apply (cancel_epi (pullback.fst c s)).mp
  rw [← Category.assoc, ← fibreRestrictAlong_coe_comp_fst s D.toBase c aj,
    Category.assoc, hφ]
  change (fibreRestrictAlong s D.toBase c aj).val ≫ ψ.val ≫ pullback.fst b s =
    pullback.fst c s ≫ q.val
  change (fibreRestrictAlong (specMap K L) D.toBase c aj).val ≫ ψ.val ≫
    pullback.fst b (specMap K L) = _
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ pullback.fst b (specMap K L)) hψ).trans
      (fibreRestrictAlong_coe_comp_fst _ _ _ _))

end JacobianVarieties.Albanese

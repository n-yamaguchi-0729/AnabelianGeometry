/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Geometry.Picard.Representability.Representation
public import Nyll.AlgebraicCurves.Geometry.Picard.AlgebraicEquivalence.AlgebraicEquivalencePointDifference
public import Nyll.AlgebraicCurves.Geometry.Picard.AbelJacobi.AbelJacobiFamily
public import Nyll.AlgebraicCurves.RelativeDivisors.LineBundles.RelEffCartierDivTwist2
public import Nyll.AlgebraicCurves.RelativeDivisors.LineBundles.InvertibleI
import Nyll.AlgebraicCurves.Geometry.Picard.AlgebraicEquivalence.RelativeDivisorAlgebraicEquivalenceTwistModuleFibre
import Nyll.AlgebraicCurves.Geometry.Schemes.BaseChange.HomPullbackKerPowInvModuleIso
import Nyll.AlgebraicCurves.Geometry.Sheaves.Pullback.PullbackFoldrTwistIso
import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.InvertibleIdealModuleTensorInvModuleIso
import Nyll.AlgebraicCurves.RelativeDivisors.BaseChange.InvertibleTwistModulePullbackIso
import Nyll.AlgebraicCurves.RelativeDivisors.BaseChange.TwistModulePullbackIsoPullback
import Nyll.AlgebraicCurves.RelativeDivisors.BaseChange.PullbackOfPoint
import Nyll.SchemeTheory.Modules.Invertible.Rigidify
import Nyll.SchemeTheory.Modules.Invertible.Field

/-! # The diagonal classifies the Abel–Jacobi map

The normalized twist of the diagonal already satisfies the geometric fibre
condition. Naturality for relative Cartier divisors evaluates its class at
arbitrary test schemes before we forget the normalization over a field.
-/

public section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open AlgebraicGeometry AlgebraicGeometry.RelPicard NeronModelInfra GoodReductionJacobian

namespace JacobianVarieties.Picard.Proofs.Exists_abelJacobi_of_representsRelSubPic
namespace AlgebraicGeometry.RelPicard.AbelJacobiGlue

open AlgebraicCurves.Geometry.Schemes.Proofs
  Scheme_Hom_nonempty_pullback_ker_pow_invModule_iso_of_isIso.AlgebraicGeometry.BCKerGlue
open _root_.AlgebraicGeometry.Scheme.Modules.TwistComparison

theorem rigSection_snd {R : Type u} [CommRing R] {C T : Scheme.{u}} (c : C ⟶ Spec (.of R))
    (t : T ⟶ Spec (.of R)) (ε : SchemeHomOver (𝟙 _) c) :
    rigSection c t ε ≫ pullback.snd c t = 𝟙 T := by
  rw [rigSection_eq_graphOver, graphOver_snd]

/-- Over the scalar-extended curve, the first projection identifies both graph ideals. -/
theorem nonempty_pullback_fst_pointBundle_iso_pointSubBasepointModule
    (R : Type u) [CommRing R] {C : Scheme.{u}} (c : C ⟶ Spec (.of R))
    [IsSeparated c] [SmoothOfRelativeDimension 1 c]
    (ε : SchemeHomOver (𝟙 _) c) (k : Type u) [Field k] (s : Spec (.of k) ⟶ C) :
    Nonempty ((Scheme.Modules.pullback (pullback.fst (pullback.snd c (s ≫ c)) (𝟙 _))).obj
      ((RelEffCartierDiv.ofPoint c s rfl).lineBundle ⊗
        (RelEffCartierDiv.ofPoint c ((s ≫ c) ≫ ε.val) (g := s ≫ c)
          (by rw [Category.assoc (s ≫ c), ε.property, Category.comp_id])).idealModule) ≅
      pointSubBasepointModule (a := pullback.snd c (s ≫ c))
        ⟨graphOver c s rfl, graphOver_snd c s rfl⟩
        ⟨rigSection c (s ≫ c) ε, rigSection_snd c (s ≫ c) ε⟩) := by
  let t := s ≫ c
  let f := pullback.snd c t
  have : SmoothOfRelativeDimension 1 f := SmoothOfRelativeDimension.pullback_snd 1 c t
  let q := pullback.fst f (𝟙 _)
  have graph (x : Spec (.of k) ⟶ C) (hx : x ≫ c = t) :=
    both q (RelEffCartierDiv.ofPoint c x hx).isInvertible_I
      (RelEffCartierDiv.ofPoint f (graphOver c x hx) (graphOver_snd c x hx)).isInvertible_I
      (ker_comap_eq_ker q (graphOver c x hx) _
        (graphOver_fst f (graphOver c x hx) (graphOver_snd c x hx)))
  exact pair q (graph s rfl).1
    (graph (t ≫ ε.val) (by rw [Category.assoc, ε.property, Category.comp_id])).2

end AlgebraicGeometry.RelPicard.AbelJacobiGlue
end JacobianVarieties.Picard.Proofs.Exists_abelJacobi_of_representsRelSubPic

namespace AlgebraicGeometry.RelPicard

theorem exists_abelJacobi_of_representsRelSubPic
    (R : Type u) [CommRing R] {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of R))
    [IsProper c] [SmoothOfRelativeDimension 1 c] [GeometricallyIntegral c]
    (ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) c)
    (D : RelativePic0Designation R c) (h : RepresentsRelSubPic c ε (algEquivZeroCut c ε) D) :
    ∃ aj : SchemeHomOver c D.toBase,
      ε.val ≫ aj.val = D.zeroSection ∧
      ∀ (K : Type u) [Field K] (t : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of R))
          (x : SchemeHomOver t c),
        Nonempty ((h.poincare.pullbackAlong
            ⟨x.val ≫ aj.val, (Category.assoc _ _ _).trans ((congrArg
              (x.val ≫ ·) aj.property).trans x.property)⟩).L ≅
          (RelEffCartierDiv.ofPoint c x.val x.property).lineBundle ⊗
            (RelEffCartierDiv.ofPoint c (t ≫ ε.val)
              ((Category.assoc _ _ _).trans
                  ((congrArg (t ≫ ·) ε.property).trans (Category.comp_id t)))).idealModule) := by
  let Δ := RelEffCartierDiv.ofPoint c (𝟙 C) (Category.id_comp c)
  obtain ⟨line, marked⟩ := Δ.isInvertible_twistModule_and_nonempty_pullback_iso c ε
  let M : RigidifiedLineBundle c ε c := ⟨_, line, marked⟩
  have member : (algEquivZeroCut c ε).P c M :=
    fun k _ _ s => Δ.isAlgEquivZero_twistModule_fibre c ε k s
  let j := h.classify c M member
  have eval {T : Scheme.{u}} {t : T ⟶ Spec (.of R)} (x : SchemeHomOver t c) :
      Nonempty ((h.poincare.pullbackAlong (postComp j x)).L ≅
        Scheme.Modules.rigidify (rigSection c t ε) (pullback.snd c t)
          ((RelEffCartierDiv.ofPoint c x.val x.property).lineBundle ⊗
            (sectionIdeal c ε t).module)) := by
    obtain ⟨a⟩ := h.classify_at c M member x
    obtain ⟨b⟩ := RelEffCartierDiv.nonempty_twistModule_pullbackAlong_iso_pullback c ε x Δ
    have point : Δ.pullbackAlong x.val x.property = RelEffCartierDiv.ofPoint c x.val x.property :=
      (RelEffCartierDiv.pullbackAlong_ofPoint c (𝟙 C) (Category.id_comp c) x.val x.property).trans
        (RelEffCartierDiv.ofPoint_congr c (Category.comp_id x.val) (by rw [Category.comp_id,
          x.property]) x.property)
    rw [point, RelEffCartierDiv.twistModule_def, pow_one] at b
    exact ⟨a ≪≫ b.symm⟩
  refine ⟨j, ?_, ?_⟩
  · obtain ⟨a⟩ := eval ε
    let E := RelEffCartierDiv.ofPoint c ε.val ε.property
    have eq : sectionIdeal c ε (𝟙 _) = E.I :=
      congrArg (fun D : RelEffCartierDiv c 1 (𝟙 _) => D.I) (RelEffCartierDiv.ofPoint_congr c
        (Category.id_comp ε.val)
        (by rw [Category.id_comp, ε.property]) ε.property)
    rw [eq] at a
    obtain ⟨cancel⟩ := E.isInvertible_I.nonempty_module_tensor_invModule_iso.2
    let unit := RigidifiedLineBundle.unit (c := c) (ε := ε) (𝟙 (Spec (.of R)))
    have normalize := Scheme.Modules.rigidifyIsoOfTrivialization (rigSection c (𝟙 _) ε)
      (pullback.snd c (𝟙 _)) unit.L unit.rigidified.some
    exact congrArg Subtype.val (h.ext_of_iso (𝟙 _) (postComp j ε)
      ⟨D.zeroSection, D.zeroSection_toBase⟩
      ⟨a ≪≫ Scheme.Modules.rigidifyMapIso _ _ cancel ≪≫ normalize ≪≫ h.zero.some.symm⟩)
  · intro K _ t x
    let A := RelEffCartierDiv.ofPoint c x.val x.property
    let B := RelEffCartierDiv.ofPoint c (t ≫ ε.val) (g := t)
      (by rw [Category.assoc, ε.property, Category.comp_id])
    have inv := A.isInvertible_I.isInvertible_invModule.tensor B.isInvertible_I.isInvertible_module
    obtain ⟨a⟩ := eval x
    obtain ⟨triv⟩ := Scheme.Modules.IsInvertible.nonempty_iso_tensorUnit_of_field K _
      (inv.pullback (rigSection c t ε))
    exact ⟨a ≪≫ Scheme.Modules.rigidifyIsoOfTrivialization _ _ _ triv⟩

end AlgebraicGeometry.RelPicard

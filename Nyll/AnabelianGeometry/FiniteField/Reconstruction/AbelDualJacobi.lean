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
import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.InvertibleIdealModuleTensorInvModuleIso
import Nyll.AlgebraicCurves.RelativeDivisors.BaseChange.InvertibleTwistModulePullbackIso
import Nyll.AlgebraicCurves.RelativeDivisors.BaseChange.TwistModulePullbackIsoPullback
import Nyll.AlgebraicCurves.RelativeDivisors.BaseChange.PullbackOfPoint
import Nyll.SchemeTheory.Modules.Invertible.Rigidify
import Nyll.AlgebraicCurves.Geometry.Sheaves.Tensor.InvertibleIsoTensorUnitLocalRing

/-! # The Abel–Jacobi map on local test rings -/

public section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open AlgebraicGeometry AlgebraicGeometry.RelPicard NeronModelInfra GoodReductionJacobian

namespace AlgebraicGeometry.RelPicard

/-- The diagonal twist evaluates on every local test ring, including dual numbers. -/
theorem exists_abelJacobi_local
    (R : Type u) [CommRing R] {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of R))
    [IsProper c] [SmoothOfRelativeDimension 1 c] [GeometricallyIntegral c]
    (ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) c)
    (D : RelativePic0Designation R c) (h : RepresentsRelSubPic c ε (algEquivZeroCut c ε) D) :
    ∃ aj : SchemeHomOver c D.toBase,
      ε.val ≫ aj.val = D.zeroSection ∧
      ∀ (K : Type u) [CommRing K] [IsLocalRing K]
          (t : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of R))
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
  · intro K _ _ t x
    let A := RelEffCartierDiv.ofPoint c x.val x.property
    let B := RelEffCartierDiv.ofPoint c (t ≫ ε.val) (g := t)
      (by rw [Category.assoc, ε.property, Category.comp_id])
    have inv := A.isInvertible_I.isInvertible_invModule.tensor B.isInvertible_I.isInvertible_module
    obtain ⟨a⟩ := eval x
    obtain ⟨triv⟩ :=
      (inv.pullback (rigSection c t ε)).nonempty_iso_tensorUnit_of_isLocalRing
    exact ⟨a ≪≫ Scheme.Modules.rigidifyIsoOfTrivialization _ _ _ triv⟩

end AlgebraicGeometry.RelPicard

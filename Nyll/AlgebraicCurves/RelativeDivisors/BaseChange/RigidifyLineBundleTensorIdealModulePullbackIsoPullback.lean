/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.CategoryTheory.EqToHom
public import Mathlib.CategoryTheory.Monoidal.Category
public import Nyll.AlgebraicCurves.Geometry.Picard.Functor.Functor
public import Nyll.AlgebraicCurves.RelativeDivisors.Cartier.RelEffCartierDiv
public import Nyll.AlgebraicCurves.RelativeDivisors.Support.RelEffCartierDivSupportedIn
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.IdealSheafModule
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.IdealSheafModuleMaps
public import Nyll.SchemeTheory.Modules.Tensor.PullbackMonoidal
public import Nyll.SchemeTheory.Modules.Tensor.Monoidal
public import Nyll.SchemeTheory.Modules.Invertible.Rigidify
public import Nyll.AlgebraicCurves.RelativeDivisors.Cartier.Cartier
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Pullback.InvertiblePullbackRigidifyIso
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Tensor.InvertibleTensor
public import Nyll.AlgebraicCurves.RelativeDivisors.Support.InvertibleISupportedIn
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.InvertibleIdealInvertibleModule
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.InvertibleIdealInvertibleInvModule
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.InvertibleIdealIsoPullbackModuleComparison
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.InvertibleIdealPullbackInvModuleIso
public import Nyll.AlgebraicCurves.RelativeDivisors.LineBundles.RelEffCartierDivTwist2
public import Nyll.AlgebraicCurves.RelativeDivisors.BaseChange.PullbackLineBundlePullbackIso

/-! # Base change of a rigidified difference -/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
  NeronModelInfra

universe u

namespace AlgebraicGeometry.RelEffCartierDiv

/-- Compare arbitrary compensating ideals when the original ideal and its comap are invertible. -/
theorem pullback_rigidifiedDifference
    {R : Type u} [CommRing R] {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of R)) [IsSeparated c]
    (ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) c)
    (U : C.Opens) [SmoothOfRelativeDimension 1 (U.ι ≫ c)]
    {r : ℕ} {T T' : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of R)}
    {t' : T' ⟶ Spec (CommRingCat.of R)} (ψ : SchemeHomOver t' t)
    (D : RelEffCartierDiv c r t) (hD : D.SupportedIn U) (J : (pullback c t).IdealSheafData)
    (hJ : J.IsInvertible) (hJ' : (J.comap (RelPicard.baseChangeSnd c ψ)).IsInvertible) :
    Nonempty ((D.pullbackAlong ψ.val ψ.property).rigidifiedDifference c ε
      (J.comap (RelPicard.baseChangeSnd c ψ)) ≅
      (Scheme.Modules.pullback (RelPicard.baseChangeSnd c ψ)).obj
        (D.rigidifiedDifference c ε J)) := by
  let m := RelPicard.baseChangeSnd c ψ
  have cmp := Scheme.IdealSheafData.IsInvertible.isIso_pullbackModuleComparison m hJ hJ'
  have inv := (isInvertible_I_of_supportedIn U D hD).isInvertible_invModule.tensor
    hJ.isInvertible_module
  obtain ⟨line⟩ := pullback_lineBundle_supported c U ψ D hD
  let tensor := Scheme.Modules.pullbackTensorObjIso m D.lineBundle J.module ≪≫
    (line ⊗ᵢ @asIso _ _ _ _ _ cmp)
  exact (Scheme.Modules.IsInvertible.nonempty_pullback_rigidify_iso
    (σ := RelPicard.rigSection c t ε) (q := pullback.snd c t)
    (σ' := RelPicard.rigSection c t' ε) (q' := pullback.snd c t')
    ψ.val m (RelPicard.rigSection_baseChangeSnd c ε ψ)
      (mapOnProdOver_snd c ψ.val ψ.property) inv).map
      fun e => (e ≪≫ Scheme.Modules.rigidifyMapIso (RelPicard.rigSection c t' ε)
        (pullback.snd c t') tensor).symm

theorem nonempty_rigidify_lineBundle_tensor_idealModule_pullbackAlong_iso_pullback_of_supportedIn
    {R : Type u} [CommRing R] {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of R)) [IsSeparated c]
    (ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) c)
    (U : C.Opens) [SmoothOfRelativeDimension 1 (U.ι ≫ c)]
    {ρ : ℕ} (E : RelEffCartierDiv c ρ (𝟙 (Spec (CommRingCat.of R)))) (hEU : E.SupportedIn U)
    {r : ℕ} {T T' : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of R)} {t' : T' ⟶ Spec (CommRingCat.of
      R)}
    (ψ : SchemeHomOver t' t) (D : RelEffCartierDiv c r t) (hDU : D.SupportedIn U) :
    Nonempty (Scheme.Modules.rigidify (RelPicard.rigSection c t' ε) (pullback.snd c t')
          ((D.pullbackAlong ψ.val ψ.property).lineBundle ⊗ (E.pullbackAlong t' (Category.comp_id
            t')).idealModule) ≅
      (Scheme.Modules.pullback (RelPicard.baseChangeSnd c ψ)).obj
        (Scheme.Modules.rigidify (RelPicard.rigSection c t ε) (pullback.snd c t)
          (D.lineBundle ⊗ (E.pullbackAlong t (Category.comp_id t)).idealModule))) := by
  obtain ⟨φ, rfl⟩ := ψ
  let F := E.pullbackAlong t (Category.comp_id t)
  have comp : F.pullbackAlong φ rfl = E.pullbackAlong (φ ≫ t) (Category.comp_id _) :=
    E.pullbackAlong_comp t (Category.comp_id t) φ rfl
  rw [← comp]
  exact pullback_rigidifiedDifference c ε U ⟨φ, rfl⟩ D hDU F.I
    (isInvertible_I_of_supportedIn U F (hEU.pullbackAlong t (Category.comp_id t)))
    (isInvertible_I_of_supportedIn U (F.pullbackAlong φ rfl)
      ((hEU.pullbackAlong t (Category.comp_id t)).pullbackAlong φ rfl))

end AlgebraicGeometry.RelEffCartierDiv

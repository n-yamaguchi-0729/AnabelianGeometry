/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Geometry.Curves.SmoothProperCurveBase
public import Nyll.SchemeTheory.Modules.Functoriality.AffinePullbackSections
public import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
public import Nyll.AlgebraicCurves.Geometry.Curves.SmoothProperCurveFiniteMapData

/-! # Finite quotients of an affine chart inside a separated scheme -/

@[expose] public section

open CategoryTheory CategoryTheory.Limits NeronModelInfra
open scoped TensorProduct

universe u

namespace AlgebraicGeometry.SmoothProperCurve

theorem finite_quotient_chart {S B : Type u} [CommRing S] [CommRing B] [Algebra S B]
    [Module.Finite S B] {Y : Scheme.{u}} (q : Y ⟶ Spec (.of S)) [IsSeparated q]
    {V : Y.Opens} (aff : IsAffineOpen V) :
    let _ := Scheme.TwoAffineOpenCover.algebraOfHom q V
    ∀ a : Γ(Y, V) →ₐ[S] B, Function.Surjective a →
      ∃ i : Spec (.of B) ⟶ Y, IsClosedImmersion i ∧ i ≫ q = specMap S B := by
  intro coeff a onto
  let j := Spec.map (CommRingCat.ofHom a.toRingHom)
  have : IsClosedImmersion j := IsClosedImmersion.spec_of_surjective _ onto
  have square : (j ≫ aff.fromSpec) ≫ q = specMap S B := by
    rw [Category.assoc, ← Scheme.TwoAffineOpenCover.specMap_algebraMap_eq_fromSpec_comp q aff]
    unfold j specMap Scheme.TwoAffineOpenCover.specMap
    rw [← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext a.comp_algebraMap)
  have : IsFinite (specMap S B) := by
    apply (IsFinite.SpecMap_iff _).mpr
    exact RingHom.finite_algebraMap.mpr inferInstance
  have : IsProper ((j ≫ aff.fromSpec) ≫ q) := square.symm ▸ (inferInstance : IsProper (specMap S B))
  exact ⟨_, (IsClosedImmersion.iff_isProper_and_mono _).mpr
    ⟨IsProper.of_comp (j ≫ aff.fromSpec) q, inferInstance⟩, square⟩

theorem exists_isClosedImmersion_levelSet
    (R : Type u) [CommRing R] {C : Scheme.{u}} (c : C ⟶ Spec (.of R)) [IsSeparated c]
    (U₀ : C.Opens) (hU₀ : IsAffineOpen U₀) (f : Γ(C, U₀))
    (S : Type u) [CommRing S] [Algebra R S] (s : S)
    (hfin : let _ := Scheme.TwoAffineOpenCover.algebraOfHom c U₀
            Module.Finite S (coordinateLevel c f s)) :
    let _ := Scheme.TwoAffineOpenCover.algebraOfHom c U₀
    ∃ i : Spec (.of (coordinateLevel c f s)) ⟶ pullback c (specMap R S),
      IsClosedImmersion i ∧ i ≫ baseChange R c S = specMap S (coordinateLevel c f s) := by
  intro coeff
  let V := (pullback.fst c (specMap R S)) ⁻¹ᵁ U₀
  let _ := Scheme.TwoAffineOpenCover.algebraOfHom (baseChange R c S) V
  obtain ⟨aff, e, -⟩ := Scheme.TwoAffineOpenCover.AffineBaseChange.tensorChart c S U₀ hU₀
  let I := Ideal.span {(1 : S) ⊗ₜ[R] f - s ⊗ₜ[R] (1 : Γ(C, U₀))}
  have : Module.Finite S (coordinateLevel c f s) := hfin
  exact finite_quotient_chart (B := coordinateLevel c f s) (baseChange R c S) aff
    ((Ideal.Quotient.mkₐ S I).comp e.symm.toAlgHom)
    (Ideal.Quotient.mk_surjective.comp e.symm.surjective)

end AlgebraicGeometry.SmoothProperCurve

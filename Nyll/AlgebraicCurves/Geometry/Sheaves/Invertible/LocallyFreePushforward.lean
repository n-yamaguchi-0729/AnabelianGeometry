/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Cohomology.Cech.TwoChart.TwoAffineEulerCharacteristicConstancy
public import Nyll.AlgebraicCurves.Cohomology.Cech.TwoChart.TwoAffineCoverCechSectionsOfBaseChangeEquiv
public import Nyll.AlgebraicCurves.Cohomology.Cech.BaseChange.TwoChartCechMumfordProjectiveKer
public import Nyll.AlgebraicCurves.Geometry.Schemes.Cohomology.TwoAffineCoverLinearEquivSectionsOfH0
public import Nyll.SchemeTheory.Modules.Quasicoherent.IsoFromTildeGammaPushforward
public import Nyll.SchemeTheory.Modules.Quasicoherent.LocallyFreeTilde

/-! # Local freeness of pushforwards via two-chart cohomology -/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite TensorProduct

universe u

namespace AlgebraicGeometry.Scheme.Modules

open AlgebraicGeometry.Scheme.TwoAffineOpenCover

variable {A : Type u} [CommRing A] {X : Scheme.{u}} (π : X ⟶ Spec (.of A))

/-- Both modules consist of sections on the whole source. The affine
sections functor additionally restricts along the identity open inclusion. -/
noncomputable def pushforwardChartSections (F : X.Modules) :
    let := moduleSectionsOfHom π F ⊤
    (moduleSpecΓFunctor (R := .of A)).obj ((pushforward π).obj F) ≃ₗ[A] Γ(F, ⊤) := by
  let := moduleSectionsOfHom π F ⊤
  refine {
    toFun := fun z => z, invFun := fun z => z, left_inv := fun _ => rfl,
    right_inv := fun _ => rfl, map_add' := fun _ _ => rfl, map_smul' := ?_ }
  intro a z
  let r := (Scheme.ΓSpecIso (.of A)).inv.hom a
  let Y := Spec (.of A)
  change (show Γ(X, ⊤) from (π.app ⊤).hom
      ((Y.presheaf.map (homOfLE (le_top : (⊤ : Y.Opens) ≤ ⊤)).op).hom r))
      • (show Γ(F, ⊤) from z) = (π.appLE ⊤ ⊤ le_top).hom r • (show Γ(F, ⊤) from z)
  rw [Subsingleton.elim (homOfLE (le_top : (⊤ : Y.Opens) ≤ ⊤)) (𝟙 _),
    op_id, CategoryTheory.Functor.map_id]
  have top : π.appLE ⊤ ⊤ le_top = π.app ⊤ := Scheme.Hom.appLE_eq_app _
  rw [top]
  rfl

/-- Vanishing of H¹ on field fibres controls arbitrary scalar extensions of H⁰.
Finiteness of the two cohomology modules suffices here. -/
theorem twoChartProjective [IsNoetherianRing A] [Flat π] (𝒱 : X.TwoAffineOpenCover)
    (F : X.Modules) (line : IsInvertible F)
    (finite : Module.Finite A (𝒱.sectionsOf π F).H0 ∧ Module.Finite A (𝒱.sectionsOf π F).H1)
    (vanish : ∀ (K : Type u) [Field K] [Algebra A K],
      Subsingleton ((𝒱.pullback π K).sectionsOf (Limits.pullback.snd π (specMap A K))
        ((Scheme.Modules.pullback (Limits.pullback.fst π (specMap A K))).obj F)).H1) :
    let S := 𝒱.sectionsOf π F
    Module.Projective A S.H0 ∧
      (∀ (B : Type u) [CommRing B] [Algebra A B],
        Function.Bijective (TwoChartCech.kerBaseChangeHom S.cechDiff B)) ∧
      ∀ (K : Type u) [Field K] [Algebra A K],
        Module.finrank K (K ⊗[A] S.H0) = Module.finrank K
          (LinearMap.ker (S.cechDiff.baseChange K)) := by
  let S := 𝒱.sectionsOf π F
  have : Module.Flat A S.M0 := flat_local_sections π F line 𝒱.isAffineOpen_U0
  have : Module.Flat A S.M1 := flat_local_sections π F line 𝒱.isAffineOpen_U1
  have : Module.Flat A (S.M0 × S.M1) := Module.Flat.prod
  have : Module.Flat A S.M01 := flat_local_sections π F line 𝒱.isAffineOpen_inf
  have : Module.Finite A (LinearMap.ker S.cechDiff) := finite.1
  have : Module.Finite A (S.M01 ⧸ LinearMap.range S.cechDiff) := finite.2
  apply TwoChartCech.Mumford.projective_ker_of_fibre_surjective S.cechDiff
  intro K _ _
  obtain ⟨⟨e⟩, _⟩ := 𝒱.exists_cech_sectionsOf_baseChange_equiv_of_locallyTrivial
    π F line.exists_trivialization K
  rw [← LinearMap.range_eq_top, ← Submodule.Quotient.subsingleton_iff]
  exact (e.trans (S.cechDiff.cokernelBaseChangeEquiv K).symm).toEquiv.subsingleton_congr.mp
    (vanish K)

theorem isLocallyFreeOfRank_pushforward_of_twoAffineOpenCover
    {A : Type u} [CommRing A] [IsNoetherianRing A] {X : Scheme.{u}} (π : X ⟶ Spec (.of A)) [Flat π]
    (𝒱 : X.TwoAffineOpenCover) (F : X.Modules)
    (htriv : ∀ x : X, ∃ (V : X.Opens), x ∈ V ∧
      Nonempty ((Scheme.Modules.pullback V.ι).obj F ≅ SheafOfModules.unit V.toScheme.ringCatSheaf))
    (hfin : Module.Finite A (𝒱.sectionsOf π F).H0 ∧ Module.Finite A (𝒱.sectionsOf π F).H1) (n : ℕ)
    (hfib : ∀ (K : Type u) [Field K] [Algebra A K],
      Subsingleton ((𝒱.pullback π K).sectionsOf (pullback.snd π
          (Scheme.TwoAffineOpenCover.specMap A K))
        ((Scheme.Modules.pullback (pullback.fst π (Scheme.TwoAffineOpenCover.specMap A K))).obj
            F)).H1 ∧
      Module.finrank K ((𝒱.pullback π K).sectionsOf (pullback.snd π
          (Scheme.TwoAffineOpenCover.specMap A K))
        ((Scheme.Modules.pullback (pullback.fst π (Scheme.TwoAffineOpenCover.specMap A K))).obj
            F)).H0 = n) :
    Scheme.Modules.IsLocallyFreeOfRank n ((Scheme.Modules.pushforward π).obj F) := by
  obtain ⟨proj, _, ranks⟩ := twoChartProjective π 𝒱 F ⟨htriv⟩ hfin
    (fun K _ _ => (hfib K).1)
  let P := (moduleSpecΓFunctor (R := .of A)).obj ((pushforward π).obj F)
  let := moduleSectionsOfHom π F ⊤
  obtain ⟨cycles, _⟩ := 𝒱.exists_linearEquiv_sectionsOf_H0 π F
  let e : P ≃ₗ[A] (𝒱.sectionsOf π F).H0 := (pushforwardChartSections π F).trans cycles
  have : Module.Projective A P := Module.Projective.of_equiv e.symm
  have : Module.Finite A (𝒱.sectionsOf π F).H0 := hfin.1
  have : Module.Finite A P := Module.Finite.equiv e.symm
  have := isIso_fromTildeGamma_pushforward_of_locallyTrivial π 𝒱 F htriv
  apply IsLocallyFreeOfRank.of_iso (asIso (fromTildeΓ (R := .of A) ((pushforward π).obj F)))
  apply isLocallyFreeOfRank_tilde (R := .of A) P n
  intro K _ _
  obtain ⟨_, ⟨fiber⟩, _⟩ :=
    𝒱.exists_cech_sectionsOf_baseChange_equiv_of_locallyTrivial π F htriv K
  exact (LinearEquiv.baseChange A K _ _ e).finrank_eq.trans
    ((ranks K).trans (fiber.finrank_eq.symm.trans (hfib K).2))

end AlgebraicGeometry.Scheme.Modules

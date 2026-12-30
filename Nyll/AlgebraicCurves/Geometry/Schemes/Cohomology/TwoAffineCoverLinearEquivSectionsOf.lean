/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Cohomology.Cech.TwoChart.SectionsOf
public import Nyll.SchemeTheory.Cohomology.Cech.TwoChartCech

import Nyll.AlgebraicCurves.Cohomology.Cech.TwoChart.SectionsLinearEquivH0H1
import Nyll.AlgebraicCurves.Cohomology.Cech.Comparison.FinrankModulesPullbackEq
import Nyll.SchemeTheory.Cohomology.Sheaves.ModuleSheafPresheaf
import Nyll.SchemeTheory.Cohomology.Sheaves.OModulePresheafConstructions
import StacksFrontier.AlgebraicGeometry.ConormalAffineShape.PullbackIso

/-! # Transport of two-chart cohomology along isomorphisms -/

public section

open CategoryTheory TopologicalSpace
open AlgebraicGeometry.Scheme.Modules (toOModulePresheaf toOModulePresheafHom)

universe u

namespace AlgebraicGeometry.Scheme.TwoAffineOpenCover

section ModuleIso

variable {R : Type u} [CommRing R] {X' : Scheme.{u}} (x' : X' ⟶ Spec (.of R))
  (𝒱' : X'.TwoAffineOpenCover) {M' P : X'.Modules} (ψ : M' ≅ P)

private noncomputable def appEquiv (U : X'.Opens) :
    (toOModulePresheaf x' M').obj U ≃ₗ[R] (toOModulePresheaf x' P).obj U where
  toLinearMap := (toOModulePresheafHom x' ψ.hom).app U
  invFun := (toOModulePresheafHom x' ψ.inv).app U
  left_inv m := by
    change (ψ.hom.app U ≫ ψ.inv.app U) m = m
    rw [← Scheme.Modules.Hom.comp_app, ψ.hom_inv_id, Scheme.Modules.Hom.id_app]
    rfl
  right_inv m := by
    change (ψ.inv.app U ≫ ψ.hom.app U) m = m
    rw [← Scheme.Modules.Hom.comp_app, ψ.inv_hom_id, Scheme.Modules.Hom.id_app]
    rfl

include ψ in
/-- A module isomorphism induces linear equivalences in both degrees on the same cover. -/
theorem sectionsOf_linearEquiv_of_moduleIso :
    Nonempty ((𝒱'.sectionsOf x' M').H0 ≃ₗ[R] (𝒱'.sectionsOf x' P).H0) ∧
      Nonempty ((𝒱'.sectionsOf x' M').H1 ≃ₗ[R] (𝒱'.sectionsOf x' P).H1) := by
  let S := 𝒱'.sectionsOf x' M'
  let S' := 𝒱'.sectionsOf x' P
  exact (S.nonempty_linearEquiv_H0_and_H1_of_linearEquiv S'
    (appEquiv x' ψ 𝒱'.U0) (appEquiv x' ψ 𝒱'.U1) (appEquiv x' ψ (𝒱'.U0 ⊓ 𝒱'.U1))
    (LinearMap.congr_fun ((toOModulePresheafHom x' ψ.hom).naturality inf_le_left))
    (LinearMap.congr_fun ((toOModulePresheafHom x' ψ.hom).naturality inf_le_right))).1

end ModuleIso

private def preimageCover {X X' : Scheme.{u}} (φ : X ≅ X') (𝒱' : X'.TwoAffineOpenCover) :
    X.TwoAffineOpenCover where
  U0 := φ.hom ⁻¹ᵁ 𝒱'.U0
  U1 := φ.hom ⁻¹ᵁ 𝒱'.U1
  isAffineOpen_U0 := 𝒱'.isAffineOpen_U0.preimage_of_isIso φ.hom
  isAffineOpen_U1 := 𝒱'.isAffineOpen_U1.preimage_of_isIso φ.hom
  sup_eq_top := by rw [← Scheme.Hom.preimage_sup, 𝒱'.sup_eq_top]; rfl
  isAffineOpen_inf := by
    rw [← Scheme.Hom.preimage_inf]
    exact 𝒱'.isAffineOpen_inf.preimage_of_isIso φ.hom

theorem exists_linearEquiv_sectionsOf_of_iso
    {R : Type u} [CommRing R] {X X' : Scheme.{u}} (x : X ⟶ Spec (CommRingCat.of R)) (x' : X' ⟶
        Spec (CommRingCat.of R))
    (φ : X ≅ X') (hφ : φ.hom ≫ x' = x) (𝒱' : X'.TwoAffineOpenCover) (M' : X'.Modules) (M :
        X.Modules)
    (e : M ≅ (Scheme.Modules.pullback φ.hom).obj M') :
    ∃ 𝒱 : X.TwoAffineOpenCover, 𝒱.U0 = φ.hom ⁻¹ᵁ 𝒱'.U0 ∧ 𝒱.U1 = φ.hom ⁻¹ᵁ 𝒱'.U1 ∧
      Nonempty ((𝒱.sectionsOf x M).H0 ≃ₗ[R] (𝒱'.sectionsOf x' M').H0) ∧
      Nonempty ((𝒱.sectionsOf x M).H1 ≃ₗ[R] (𝒱'.sectionsOf x' M').H1) := by
  subst x
  let 𝒱 := preimageCover φ 𝒱'
  let S := 𝒱'.sectionsOf x' M'
  let P := (Scheme.Modules.pullback φ.hom).obj M'
  let T := 𝒱.sectionsOf (φ.hom ≫ x') P
  let iso := OModulePresheaf.pullbackSectionsEquiv x' φ.hom M'
  obtain ⟨⟨a0⟩, ⟨a1⟩⟩ := (S.nonempty_linearEquiv_H0_and_H1_of_linearEquiv T
    (iso 𝒱'.U0) (iso 𝒱'.U1) (iso (𝒱'.U0 ⊓ 𝒱'.U1))
    (OModulePresheaf.pullbackSectionsEquiv_res x' φ.hom M' inf_le_left)
    (OModulePresheaf.pullbackSectionsEquiv_res x' φ.hom M' inf_le_right)).1
  obtain ⟨⟨b0⟩, ⟨b1⟩⟩ := 𝒱.sectionsOf_linearEquiv_of_moduleIso (φ.hom ≫ x') e
  exact ⟨𝒱, rfl, rfl, ⟨b0.trans a0.symm⟩, ⟨b1.trans a1.symm⟩⟩

variable {k : Type u} [Field k] {X : Scheme.{u}} (x : X ⟶ Spec (CommRingCat.of k))
  (𝒱 : X.TwoAffineOpenCover) {M M' : X.Modules} (e : M ≅ M')

include e

/-- A module isomorphism preserves both section cohomology dimensions on the fixed cover. -/
theorem finrank_sectionsOf_H0_H1_congr :
    Module.finrank k (𝒱.sectionsOf x M).H0 = Module.finrank k (𝒱.sectionsOf x M').H0 ∧
      Module.finrank k (𝒱.sectionsOf x M).H1 = Module.finrank k (𝒱.sectionsOf x M').H1 := by
  obtain ⟨⟨e₀⟩, ⟨e₁⟩⟩ := 𝒱.sectionsOf_linearEquiv_of_moduleIso x e
  exact ⟨e₀.finrank_eq, e₁.finrank_eq⟩

/-- The Euler characteristic computed on a fixed cover is invariant under module isomorphism. -/
theorem eulerChar_sectionsOf_congr :
    (Module.finrank k (𝒱.sectionsOf x M).H0 : ℤ) - Module.finrank k (𝒱.sectionsOf x M).H1 =
      (Module.finrank k (𝒱.sectionsOf x M').H0 : ℤ) - Module.finrank k (𝒱.sectionsOf x M').H1 := by
  obtain ⟨h₀, h₁⟩ := 𝒱.finrank_sectionsOf_H0_H1_congr x e
  rw [h₀, h₁]

/-- The dimension of first cohomology on a fixed cover is invariant under module isomorphism. -/
theorem finrank_sectionsOf_H1_congr :
    Module.finrank k (𝒱.sectionsOf x M).H1 = Module.finrank k (𝒱.sectionsOf x M').H1 := by
  exact (𝒱.finrank_sectionsOf_H0_H1_congr x e).2

end AlgebraicGeometry.Scheme.TwoAffineOpenCover

namespace AlgebraicCurves.Geometry.Schemes.Proofs
namespace Scheme_TwoAffineOpenCover_exists_linearEquiv_sectionsOf_of_iso


open _root_.CategoryTheory
open _root_.CategoryTheory.Limits
open _root_.AlgebraicGeometry
open _root_.TopologicalSpace
open _root_.Opposite

namespace AlgebraicGeometry
open _root_.AlgebraicGeometry
namespace Scheme
open _root_.AlgebraicGeometry.Scheme
namespace TwoAffineOpenCover
open _root_.AlgebraicGeometry.Scheme.TwoAffineOpenCover
namespace Trans
open _root_.AlgebraicGeometry.Scheme.TwoAffineOpenCover
open _root_.AlgebraicGeometry.Scheme
open _root_.AlgebraicGeometry

section Generic

variable {R : Type u} [CommRing R] {𝒰 𝒰' : TwoChartCech.Cover.{u, u} R}
  (S : TwoChartCech.Sections.{u, u, u} 𝒰) (S' : TwoChartCech.Sections.{u, u, u} 𝒰')

theorem h0h1_of_equiv (g0 : S.M0 ≃ₗ[R] S'.M0) (g1 : S.M1 ≃ₗ[R] S'.M1) (g01 : S.M01 ≃ₗ[R] S'.M01)
    (h0 : ∀ m, S'.r0 (g0 m) = g01 (S.r0 m)) (h1 : ∀ m, S'.r1 (g1 m) = g01 (S.r1 m)) :
    Nonempty (S.H0 ≃ₗ[R] S'.H0) ∧ Nonempty (S.H1 ≃ₗ[R] S'.H1) :=
  (S.nonempty_linearEquiv_H0_and_H1_of_linearEquiv S' g0 g1 g01
    (fun m => (h0 m).symm) (fun m => (h1 m).symm)).1

end Generic

section ModuleIso

variable {R : Type u} [CommRing R] {X' : Scheme.{u}} (x' : X' ⟶ Spec (.of R))
  (𝒱' : X'.TwoAffineOpenCover) {M' P : X'.Modules} (ψ : M' ≅ P)

/-- The linear equivalence on sections induced by the module isomorphism ψ. -/
noncomputable def appEquiv (U : X'.Opens) :
    letI := moduleSectionsOfHom x' M' U; letI := moduleSectionsOfHom x' P U
    Γ(M', U) ≃ₗ[R] Γ(P, U) :=
  _root_.AlgebraicGeometry.Scheme.TwoAffineOpenCover.appEquiv x' ψ U

theorem appEquiv_apply (U : X'.Opens) (m : Γ(M', U)) :
    letI := moduleSectionsOfHom x' M' U; letI := moduleSectionsOfHom x' P U
    appEquiv x' ψ U m = ψ.hom.app U m := by rfl

theorem app_res {U V : X'.Opens} (i : V ⟶ U) (m : Γ(M', U)) :
    ψ.hom.app V (M'.presheaf.map i.op m) = P.presheaf.map i.op (ψ.hom.app U m) :=
  ConcreteCategory.congr_hom (ψ.hom.mapPresheaf.naturality i.op) m

end ModuleIso

section Push

variable {R : Type u} [CommRing R] {X X' : Scheme.{u}} (x : X ⟶ Spec (.of R)) (x' : X' ⟶ Spec
    (.of R))
  (φ : X ≅ X') (hφ : φ.hom ≫ x' = x) (𝒱' : X'.TwoAffineOpenCover) (M : X.Modules)

/-- The two-affine-open cover obtained by inverse image along the scheme isomorphism φ. -/
def preimageCover : X.TwoAffineOpenCover :=
  _root_.AlgebraicGeometry.Scheme.TwoAffineOpenCover.preimageCover φ 𝒱'

theorem preimageCover_U0 : (preimageCover φ 𝒱').U0 = φ.hom ⁻¹ᵁ 𝒱'.U0 := by rfl
theorem preimageCover_U1 : (preimageCover φ 𝒱').U1 = φ.hom ⁻¹ᵁ 𝒱'.U1 := by rfl

include hφ in
theorem scalar_eq (U : X'.Opens) (r : R) :
    (algebraOfHom x (φ.hom ⁻¹ᵁ U)).algebraMap r = φ.hom.app U ((algebraOfHom x' U).algebraMap r)
        := by
  subst x
  rw [← Scheme.Hom.appLE_eq_app]
  exact (OModulePresheaf.appLE_algebraMap (π := x') φ.hom U r).symm

/-- Identify sections on inverse images with sections of the pushforward module. -/
noncomputable def pushEquivSections (U : X'.Opens) :
    letI := moduleSectionsOfHom x M (φ.hom ⁻¹ᵁ U)
    letI := moduleSectionsOfHom x' ((Scheme.Modules.pushforward φ.hom).obj M) U
    Γ(M, φ.hom ⁻¹ᵁ U) ≃ₗ[R] Γ((Scheme.Modules.pushforward φ.hom).obj M, U) :=
  letI := moduleSectionsOfHom x M (φ.hom ⁻¹ᵁ U)
  letI := moduleSectionsOfHom x' ((Scheme.Modules.pushforward φ.hom).obj M) U
  { toEquiv := Equiv.refl _
    map_add' := fun _ _ => rfl
    map_smul' := fun r m => congrArg (fun a : Γ(X, φ.hom ⁻¹ᵁ U) => a • m)
      (scalar_eq x x' φ hφ U r) }

include hφ in
theorem of_pushforward :
    Nonempty (((preimageCover φ 𝒱').sectionsOf x M).H0 ≃ₗ[R]
        (𝒱'.sectionsOf x' ((Scheme.Modules.pushforward φ.hom).obj M)).H0) ∧
      Nonempty (((preimageCover φ 𝒱').sectionsOf x M).H1 ≃ₗ[R]
        (𝒱'.sectionsOf x' ((Scheme.Modules.pushforward φ.hom).obj M)).H1) :=
  (((preimageCover φ 𝒱').sectionsOf x M).nonempty_linearEquiv_H0_and_H1_of_linearEquiv
    (𝒱'.sectionsOf x' ((Scheme.Modules.pushforward φ.hom).obj M))
    (pushEquivSections x x' φ hφ M 𝒱'.U0) (pushEquivSections x x' φ hφ M 𝒱'.U1)
    (pushEquivSections x x' φ hφ M (𝒱'.U0 ⊓ 𝒱'.U1)) (fun _ => rfl) (fun _ => rfl)).1

end Push

section Adj

variable {X X' : Scheme.{u}} (φ : X ≅ X')

/-- The isomorphism to the pushforward module induced by an isomorphism to the pullback. -/
noncomputable def isoPushforward (M' : X'.Modules) (M : X.Modules)
    (e : M ≅ (Scheme.Modules.pullback φ.hom).obj M') :
    M' ≅ (Scheme.Modules.pushforward φ.hom).obj M := by
  have : (Scheme.Modules.pushforward φ.hom).IsEquivalence :=
    (Stacks.Conormal.AffineShape.pushforwardEquivalence φ).symm.isEquivalence_functor
  exact asIso ((Scheme.Modules.pullbackPushforwardAdjunction φ.hom).unit.app M') ≪≫
    (Scheme.Modules.pushforward φ.hom).mapIso e.symm

end Adj

theorem main
    {R : Type u} [CommRing R] {X X' : Scheme.{u}} (x : X ⟶ Spec (CommRingCat.of R)) (x' : X' ⟶
        Spec (CommRingCat.of R))
    (φ : X ≅ X') (hφ : φ.hom ≫ x' = x) (𝒱' : X'.TwoAffineOpenCover) (M' : X'.Modules) (M :
        X.Modules)
    (e : M ≅ (Scheme.Modules.pullback φ.hom).obj M') :
    ∃ 𝒱 : X.TwoAffineOpenCover, 𝒱.U0 = φ.hom ⁻¹ᵁ 𝒱'.U0 ∧ 𝒱.U1 = φ.hom ⁻¹ᵁ 𝒱'.U1 ∧
      Nonempty ((𝒱.sectionsOf x M).H0 ≃ₗ[R] (𝒱'.sectionsOf x' M').H0) ∧
      Nonempty ((𝒱.sectionsOf x M).H1 ≃ₗ[R] (𝒱'.sectionsOf x' M').H1) :=
  _root_.AlgebraicGeometry.Scheme.TwoAffineOpenCover.exists_linearEquiv_sectionsOf_of_iso
    x x' φ hφ 𝒱' M' M e

end AlgebraicGeometry.Scheme.TwoAffineOpenCover.Trans
end Scheme_TwoAffineOpenCover_exists_linearEquiv_sectionsOf_of_iso
end AlgebraicCurves.Geometry.Schemes.Proofs

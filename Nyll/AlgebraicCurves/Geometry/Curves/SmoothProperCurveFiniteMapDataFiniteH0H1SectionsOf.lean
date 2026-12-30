/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Geometry.Curves.SmoothProperCurveFiniteMapData
public import Nyll.AlgebraicCurves.Cohomology.Cech.TwoChart.SectionsOf
public import Nyll.AlgebraicCurves.Cohomology.Cech.TwoChart.SectionsFiniteH0
public import Nyll.AlgebraicCurves.Cohomology.Cech.TwoChart.SectionsFiniteH1
public import Nyll.SchemeTheory.Modules.Sections.FiniteSectionsLocallyTrivial
import Mathlib.RingTheory.Adjoin.Polynomial.Basic
import StacksFrontier.AlgebraicGeometry.CartierComplementDense.Basic

/-! # Cohomology of finite modules on reciprocal charts -/

@[expose] public section

open CategoryTheory NeronModelInfra

universe u

open Stacks.AlgebraicGeometry.CartierComplementDense (res_trans)

namespace AlgebraicGeometry.SmoothProperCurve.FiniteMapData

variable {R : Type u} [CommRing R] [IsNoetherianRing R] {C : Scheme.{u}} {c : C ⟶ Spec (.of R)}
    {ε : SchemeHomOver (𝟙 _) c} (F : FiniteMapData c ε)

local notation "𝒜" => F.twoAffineOpenCover.cover c

omit [IsNoetherianRing R] in
private theorem finiteOverImage {A : Type u} [CommRing A] [Algebra R A] (x : A)
    (fin : (Polynomial.aeval x : Polynomial R →ₐ[R] A).toRingHom.Finite) :
    Module.Finite (Algebra.adjoin R ({x} : Set A)) A := by
  rw [Algebra.adjoin_singleton_eq_range_aeval]
  let p : Polynomial R →ₐ[R] A := Polynomial.aeval x
  have h : ((algebraMap p.range A).comp p.rangeRestrict.toRingHom).Finite := fin
  exact RingHom.finite_algebraMap.mp (RingHom.Finite.of_comp_finite h)

omit [IsNoetherianRing R] in
private theorem product_one : (𝒜).ρ0 F.g * (𝒜).ρ1 F.f = 1 := by
  let i := (inf_comm F.V F.U).le
  have eq := congrArg (C.presheaf.map (homOfLE i).op).hom F.res_f_mul_res_g
  rw [map_mul, map_one, res_trans, res_trans, mul_comm] at eq
  exact eq

theorem finite_of_reciprocal_restrictions (D : TwoChartCech.Sections.{u, u, u} 𝒜)
    (left : Module.Finite (𝒜).A0 D.M0) (right : Module.Finite (𝒜).A1 D.M1)
    (clear₀ : ∀ x : D.M01, ∃ n : ℕ, ((𝒜).ρ0 F.g) ^ n • x ∈ LinearMap.range D.r0)
    (clear₁ : ∀ x : D.M01, ∃ n : ℕ, ((𝒜).ρ1 F.f) ^ n • x ∈ LinearMap.range D.r1)
    (ker₀ : ∀ y : D.M0, D.r0 y = 0 → ∃ n : ℕ, (show (𝒜).A0 from F.g ^ n) • y = 0)
    (ker₁ : ∀ y : D.M1, D.r1 y = 0 → ∃ n : ℕ, (show (𝒜).A1 from F.f ^ n) • y = 0) :
    Module.Finite R D.H0 ∧ Module.Finite R D.H1 := by
  have : Module.Finite (Algebra.adjoin R ({F.g} : Set (𝒜).A0)) (𝒜).A0 :=
    finiteOverImage (R := R) (A := (𝒜).A0) F.g F.finite_g
  have : Module.Finite (Algebra.adjoin R ({F.f} : Set (𝒜).A1)) (𝒜).A1 :=
    finiteOverImage (R := R) (A := (𝒜).A1) F.f F.finite_f
  have a : Module.Finite (Algebra.adjoin R ({F.g} : Set (𝒜).A0)) D.M0 :=
    Module.Finite.trans (𝒜).A0 D.M0
  have b : Module.Finite (Algebra.adjoin R ({F.f} : Set (𝒜).A1)) D.M1 :=
    Module.Finite.trans (𝒜).A1 D.M1
  exact ⟨D.finite_H0_of_chartFinite F.g F.f F.product_one a b clear₀ clear₁ ker₀ ker₁,
    D.finite_H1_of_chartFinite F.g F.f F.product_one a clear₀ clear₁⟩

omit [IsNoetherianRing R] in
theorem restriction_at_coordinate (M : C.Modules)
    (triv : ∀ x : C, ∃ V : C.Opens, x ∈ V ∧
      Nonempty ((Scheme.Modules.pullback V.ι).obj M ≅ SheafOfModules.unit V.toScheme.ringCatSheaf))
    {U W : C.Opens} (aff : IsAffineOpen U) (x : Γ(C, U)) (i : W ≤ U) (eq : W = C.basicOpen x) :
    Module.Finite Γ(C, U) Γ(M, U) ∧
    (∀ v : Γ(M, W), ∃ (n : ℕ) (w : Γ(M, U)), M.presheaf.map (homOfLE i).op w =
      (C.presheaf.map (homOfLE i).op).hom x ^ n • v) ∧
    (∀ w : Γ(M, U), M.presheaf.map (homOfLE i).op w = 0 → ∃ n : ℕ, x ^ n • w = 0) := by
  subst W
  obtain ⟨lift, kill⟩ := Scheme.Modules.isLocalization_basicOpen_of_locallyTrivial M triv ⟨U, aff⟩ x
  refine ⟨Scheme.Modules.finite_sections_of_locallyTrivial M triv ⟨U, aff⟩, fun v => ?_, kill⟩
  obtain ⟨n, w, eq⟩ := lift v
  exact ⟨n, w, eq.trans (congrArg (fun a : Γ(C, C.basicOpen x) => a • v)
    (map_pow (C.presheaf.map (homOfLE i).op).hom x n))⟩

theorem finite_H0_H1_sectionsOf (M : C.Modules)
    (triv : ∀ x : C, ∃ V : C.Opens, x ∈ V ∧
      Nonempty ((Scheme.Modules.pullback V.ι).obj M ≅ SheafOfModules.unit
        V.toScheme.ringCatSheaf)) :
    Module.Finite R (F.twoAffineOpenCover.sectionsOf c M).H0 ∧
      Module.Finite R (F.twoAffineOpenCover.sectionsOf c M).H1 := by
  obtain ⟨a, lift₀, kill₀⟩ := restriction_at_coordinate M triv F.isAffineOpen_V F.g
    inf_le_left ((inf_comm F.V F.U).trans F.inf_eq_basicOpen_g)
  obtain ⟨b, lift₁, kill₁⟩ := restriction_at_coordinate M triv F.isAffineOpen_U F.f
    inf_le_right ((inf_comm F.V F.U).trans F.inf_eq_basicOpen)
  exact F.finite_of_reciprocal_restrictions (F.twoAffineOpenCover.sectionsOf c M)
    a b lift₀ lift₁ kill₀ kill₁

end AlgebraicGeometry.SmoothProperCurve.FiniteMapData

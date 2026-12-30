/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.CharP.Frobenius
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ArtinSchreierSequence.FrobeniusSurjectivity
public import Nyll.AlgebraicCurves.Geometry.Schemes.Cohomology.TwoAffineCoverFiniteH0H1StructureSheaf

/-!
# Absolute Frobenius on the actual two-chart coherent cohomology

Frobenius preserves the original Čech coboundaries, so it acts semilinearly
on their quotient. Properness supplies the existing finite-dimensionality
theorem, and hence Frobenius minus identity is surjective. This is a
coherent-cohomology result; it does not assume or assert an unconstructed
comparison with étale cohomology.
-/

@[expose] public section

noncomputable section

namespace ArtinSchreierTheory

variable {K R : Type*} [Field K] [CommRing R] [Algebra K R]
  (p : ℕ) [Fact p.Prime] [CharP K p]

/-- The absolute Frobenius on any algebra is semilinear, including a zero algebra. -/
def algebraFrobeniusSemilinear : R →ₛₗ[frobenius K p] R where
  toFun x := x ^ p
  map_add' x y := by
    have hp : (p : R) = 0 := by
      rw [← map_natCast (algebraMap K R) p, CharP.cast_eq_zero K p, map_zero]
    obtain ⟨r, hr⟩ := exists_add_pow_prime_eq (Fact.out : p.Prime) x y
    rw [hr, hp, zero_mul, zero_mul, zero_mul, add_zero]
  map_smul' a x := by
    simp only [frobenius_def, Algebra.smul_def, mul_pow, map_pow]

end ArtinSchreierTheory

namespace TwoChartCech.Cover

variable {K : Type*} [Field K] (p : ℕ) [Fact p.Prime] [CharP K p] (𝒰 : Cover K)

/-- Absolute Frobenius sends an actual Čech coboundary to a Čech coboundary. -/
theorem structureSheaf_range_le_comap_frobenius :
    LinearMap.range 𝒰.structureSheaf.cechDiff ≤
      (LinearMap.range 𝒰.structureSheaf.cechDiff).comap
        (ArtinSchreierTheory.algebraFrobeniusSemilinear (K := K) (R := 𝒰.A01) p) := by
  rintro z ⟨⟨a₀, a₁⟩, rfl⟩
  refine ⟨(a₀ ^ p, a₁ ^ p), ?_⟩
  have hd (x₀ : 𝒰.A0) (x₁ : 𝒰.A1) :
      𝒰.structureSheaf.cechDiff (x₀, x₁) = 𝒰.ρ1 x₁ - 𝒰.ρ0 x₀ :=
    (Sections.cechDiff_apply 𝒰.structureSheaf (x₀, x₁)).trans (by
      change (1 : 𝒰.A01) * 𝒰.ρ1 x₁ - 𝒰.ρ0 x₀ = _
      rw [one_mul])
  calc
    _ = 𝒰.ρ1 (a₁ ^ p) - 𝒰.ρ0 (a₀ ^ p) := hd _ _
    _ = (𝒰.ρ1 a₁) ^ p - (𝒰.ρ0 a₀) ^ p := by rw [map_pow, map_pow]
    _ = (ArtinSchreierTheory.algebraFrobeniusSemilinear (K := K) (R := 𝒰.A01) p)
        (𝒰.ρ1 a₁ - 𝒰.ρ0 a₀) :=
      (map_sub (ArtinSchreierTheory.algebraFrobeniusSemilinear (K := K) (R := 𝒰.A01) p)
        (𝒰.ρ1 a₁) (𝒰.ρ0 a₀)).symm
    _ = _ := congrArg (ArtinSchreierTheory.algebraFrobeniusSemilinear (K := K)
      (R := 𝒰.A01) p) (hd a₀ a₁).symm

/-- Absolute Frobenius on the original quotient by Čech coboundaries. -/
def structureSheafFrobenius :
    𝒰.structureSheaf.H1 →ₛₗ[frobenius K p] 𝒰.structureSheaf.H1 :=
  (LinearMap.range 𝒰.structureSheaf.cechDiff).mapQ
    (LinearMap.range 𝒰.structureSheaf.cechDiff)
    (ArtinSchreierTheory.algebraFrobeniusSemilinear (K := K) (R := 𝒰.A01) p)
    (structureSheaf_range_le_comap_frobenius p 𝒰)

/-- Frobenius on quotient classes is the original power operation on overlap sections. -/
theorem structureSheafFrobenius_mk (a : 𝒰.A01) :
    structureSheafFrobenius p 𝒰 (Submodule.Quotient.mk a) =
      Submodule.Quotient.mk (a ^ p) := rfl

end TwoChartCech.Cover

namespace AlgebraicGeometry.Scheme.TwoAffineOpenCover

open CategoryTheory

universe u

variable {K : Type u} [Field K] [IsAlgClosed K] (p : ℕ) [Fact p.Prime] [CharP K p]
  {X : Scheme.{u}} (𝒱 : X.TwoAffineOpenCover) (c : X ⟶ Spec (CommRingCat.of K))
  [IsProper c]

/-- Properness makes the original two-chart H¹ finite-dimensional; its actual
absolute Frobenius minus identity is consequently surjective. -/
theorem structureSheafFrobenius_sub_id_surjective :
    Function.Surjective (fun v : (𝒱.structureSheafSections c).H1 =>
      TwoChartCech.Cover.structureSheafFrobenius p (𝒱.cover c) v - v) := by
  have : Module.Finite K (𝒱.structureSheafSections c).H1 :=
    (𝒱.finite_H0_H1_structureSheaf c).2
  let F := TwoChartCech.Cover.structureSheafFrobenius p (𝒱.cover c)
  exact frobeniusSemilinear_sub_id_surjective K (Fact.out : p.Prime).pos
    (𝒱.structureSheafSections c).H1 F.toAddMonoidHom (fun a v => map_smulₛₗ F a v)

/-- An overlap section is an actual Artin–Schreier difference modulo the
restrictions of two original chart sections. -/
theorem exists_artinSchreier_cech_decomposition (a : (𝒱.cover c).A01) :
    ∃ (b : (𝒱.cover c).A01) (a₀ : (𝒱.cover c).A0) (a₁ : (𝒱.cover c).A1),
      a = b ^ p - b + ((𝒱.cover c).ρ1 a₁ - (𝒱.cover c).ρ0 a₀) := by
  obtain ⟨v, hv⟩ := structureSheafFrobenius_sub_id_surjective p 𝒱 c
    (Submodule.Quotient.mk a)
  obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ v
  change (Submodule.Quotient.mk (b ^ p) : (𝒱.structureSheafSections c).H1) -
    Submodule.Quotient.mk b = Submodule.Quotient.mk a at hv
  have hq : (Submodule.Quotient.mk a : (𝒱.structureSheafSections c).H1) =
      Submodule.Quotient.mk (b ^ p - b) := by
    rw [Submodule.Quotient.mk_sub]
    exact hv.symm
  obtain ⟨⟨a₀, a₁⟩, h⟩ := (Submodule.Quotient.eq _).mp hq
  have hd : (𝒱.structureSheafSections c).cechDiff (a₀, a₁) =
      (𝒱.cover c).ρ1 a₁ - (𝒱.cover c).ρ0 a₀ :=
    (TwoChartCech.Sections.cechDiff_apply (𝒱.structureSheafSections c) (a₀, a₁)).trans (by
      change (1 : (𝒱.cover c).A01) * (𝒱.cover c).ρ1 a₁ - (𝒱.cover c).ρ0 a₀ = _
      rw [one_mul])
  exact ⟨b, a₀, a₁, (sub_eq_iff_eq_add').mp (h.symm.trans hd)⟩

end AlgebraicGeometry.Scheme.TwoAffineOpenCover

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Cohomology.Cech.TwoChart.TwoAffineCoverCechSectionsOfBaseChangeEquiv

public import Nyll.AlgebraicCurves.Cohomology.Cech.BaseChange.CoherentBaseChangeTwoTermComplexProjectiveKer
public import Nyll.SchemeTheory.Cohomology.Cech.TwoChartCech
public import Nyll.AlgebraicCurves.Geometry.Picard.Cohomology.TwoAffineFibreCechRank
public import Mathlib.RingTheory.Flat.Localization
public import Mathlib.RingTheory.Localization.Free
public import Mathlib.RingTheory.TensorProduct.Free
public import Nyll.AlgebraicCurves.Cohomology.ProjectiveSectionsBaseChange
public import Nyll.AlgebraicCurves.Cohomology.Sheaves.BaseChange.ProjectiveH0BijectiveKerBaseChangeHom
public import Mathlib.RingTheory.TensorProduct.Finite
public import Nyll.SchemeTheory.Cohomology.Sheaves.ModuleSheafPresheaf

/-! # Finite free global sections and arbitrary base change after localization -/

@[expose] public section

open AlgebraicGeometry.Scheme.Modules (toOModulePresheaf)

noncomputable section

section

universe u v

open TensorProduct
open scoped nonZeroDivisors

namespace AlgebraicCurves.Cohomology

private theorem exists_nonzero_free_tensor_of_finite
    {R : Type u} [CommRing R] [IsDomain R] [IsNoetherianRing R]
    (M : Type v) [AddCommGroup M] [Module R M] [Module.Finite R M] :
    ∃ r : R, r ≠ 0 ∧ ∀ (S : Type u) [CommRing S] [Algebra R S],
      IsUnit (algebraMap R S r) → Module.Free S (S ⊗[R] M) := by
  let : Module.FinitePresentation R M := Module.finitePresentation_of_finite R M
  obtain ⟨r, hr, hfree, _⟩ := Module.FinitePresentation.exists_free_localizedModule_powers
    R⁰ (LocalizedModule.mkLinearMap R⁰ M) (FractionRing R)
  refine ⟨r, nonZeroDivisors.ne_zero hr, ?_⟩
  intro S _ _ hu
  let L := Localization.Away r
  let ψ : L →+* S := IsLocalization.Away.lift (S := L) r hu
  let : Algebra L S := ψ.toAlgebra
  let : IsScalarTower R L S := IsScalarTower.of_algebraMap_eq'
    (IsLocalization.Away.lift_comp (S := L) r hu).symm
  let : Module.Free L (LocalizedModule.Away r M) := hfree
  let : Module.Free L (L ⊗[R] M) :=
    Module.Free.of_equiv (LocalizedModule.equivTensorProduct (Submonoid.powers r) M)
  exact Module.Free.of_equiv (TensorProduct.AlgebraTensorModule.cancelBaseChange R L S S M)

/-- A single principal localization makes the kernel of a finite free two-term
complex free and makes its original kernel comparison bijective over every
algebra of that localization. -/
theorem exists_away_free_kernel_and_kerBaseChange
    {R : Type u} [CommRing R] [IsDomain R] [IsNoetherianRing R]
    (G : CoherentBaseChange.TwoTermComplex.{u, u} R) :
    ∃ r : R, r ≠ 0 ∧
      let A := Localization.Away r
      Module.Free A (A ⊗[R] LinearMap.ker G.d) ∧
        ∀ (S : Type u) [CommRing S] [Algebra R S] [Algebra A S] [IsScalarTower R A S],
          Function.Bijective (TwoChartCech.kerBaseChangeHom G.d S) := by
  let M := LinearMap.ker G.d
  let N := G.C1 ⧸ LinearMap.range G.d
  let : Module.Finite R M := Module.Finite.of_fg (IsNoetherian.noetherian _)
  let : Module.Finite R N := Module.Finite.quotient R _
  obtain ⟨r₀, hr₀, hM⟩ := exists_nonzero_free_tensor_of_finite (R := R) M
  obtain ⟨r₁, hr₁, hN⟩ := exists_nonzero_free_tensor_of_finite (R := R) N
  let A := Localization.Away (r₀ * r₁)
  have hu₀ : IsUnit (algebraMap R A r₀) :=
    IsLocalization.Away.isUnit_of_dvd (r₀ * r₁) (dvd_mul_right r₀ r₁)
  have hu₁ : IsUnit (algebraMap R A r₁) :=
    IsLocalization.Away.isUnit_of_dvd (r₀ * r₁) (dvd_mul_left r₁ r₀)
  refine ⟨r₀ * r₁, mul_ne_zero hr₀ hr₁, hM A hu₀, ?_⟩
  intro S _ _ _ _
  let : Module.Free A (A ⊗[R] N) := hN A hu₁
  let e := G.d.cokernelBaseChangeEquiv A
  let : Module.Free A ((A ⊗[R] G.C1) ⧸ LinearMap.range (G.d.baseChange A)) :=
    Module.Free.of_equiv e.symm
  exact TwoChartCech.kerBaseChangeHom_bijective_of_flat_stage G.d A S
    (TwoChartCech.kerBaseChangeHom_bijective_of_projective_cokernel (G.d.baseChange A) S)

end AlgebraicCurves.Cohomology

end

section

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme.TwoAffineOpenCover
open scoped TensorProduct

namespace AlgebraicCurves.Cohomology

/-- On a principal open of an integral noetherian base, sections of an invertible
module on a proper flat scheme are finite free. Scalar extension to any algebra
of that principal open is computed by the actual pullback on sections. -/
theorem exists_away_finite_free_sections_and_baseChange
    {R : Type u} [CommRing R] [IsDomain R] [IsNoetherianRing R]
    {X : Scheme.{u}} (f : X ⟶ Spec (.of R)) [IsProper f] [Flat f]
    (M : X.Modules) (hM : Scheme.Modules.IsInvertible M) :
    ∃ r : R, r ≠ 0 ∧
      let A := Localization.Away r
      let πA := Limits.pullback.fst f (specMap R A)
      let MA := (Scheme.Modules.pullback πA).obj M
      let : Module A Γ(MA, ⊤) :=
        moduleSectionsOfHom (Limits.pullback.snd f (specMap R A)) MA ⊤
      let : Module R Γ(M, ⊤) := moduleSectionsOfHom f M ⊤
      Module.Finite A Γ(MA, ⊤) ∧ Module.Free A Γ(MA, ⊤) ∧
      ∃ eA : A ⊗[R] Γ(M, ⊤) ≃ₗ[A] Γ(MA, ⊤),
        (∀ (a : A) (m : Γ(M, ⊤)),
          eA (a ⊗ₜ[R] m) = a •
            (show Γ(MA, ⊤) from Scheme.Modules.pullbackLocalSection πA m)) ∧
        ∀ (S : Type u) [CommRing S] [Algebra R S] [Algebra A S] [IsScalarTower R A S],
          let πS := Limits.pullback.fst f (specMap R S)
          let MS := (Scheme.Modules.pullback πS).obj M
          let : Module S Γ(MS, ⊤) :=
            moduleSectionsOfHom (Limits.pullback.snd f (specMap R S)) MS ⊤
          ∃ e : S ⊗[A] Γ(MA, ⊤) ≃ₗ[S] Γ(MS, ⊤),
            ∀ (s : S) (a : A) (m : Γ(M, ⊤)),
              e (s ⊗ₜ[A] eA (a ⊗ₜ[R] m)) = (a • s) •
                (show Γ(MS, ⊤) from Scheme.Modules.pullbackLocalSection πS m) := by
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  let 𝒰 := Scheme.OrderedAffineCover.ofCompact X
  let F := toOModulePresheaf f M
  let d := F.d 𝒰 0
  obtain ⟨G, ι0, ι1, comm, hbc⟩ :=
    OModulePresheaf.exists_twoTermComplex_kerMapBaseChange_bijective_ofModules f M
      hM.exists_trivialization 𝒰
  have hMap := TwoChartCech.kerMap_bijective_of_baseChange_self G.d d ι0 ι1 comm (hbc R)
  obtain ⟨r, hr, hfree, hker⟩ := exists_away_free_kernel_and_kerBaseChange G
  let A := Localization.Away r
  let πA := Limits.pullback.fst f (specMap R (Localization.Away r))
  let MA := (Scheme.Modules.pullback πA).obj M
  let : Module (Localization.Away r) Γ(MA, ⊤) :=
    moduleSectionsOfHom (Limits.pullback.snd f (specMap R (Localization.Away r))) MA ⊤
  let : Module R Γ(M, ⊤) := moduleSectionsOfHom f M ⊤
  let eΓ : LinearMap.ker G.d ≃ₗ[R] Γ(M, ⊤) :=
    (LinearEquiv.ofBijective (TwoChartCech.kerMap G.d d ι0 ι1 comm) hMap).trans
      (OModulePresheaf.sectionsEquivH0 f M 𝒰).symm
  let : Module.Finite R (LinearMap.ker G.d) := Module.Finite.of_fg (IsNoetherian.noetherian _)
  let : Module.Finite R Γ(M, ⊤) := Module.Finite.equiv eΓ
  let : Module.Free A (A ⊗[R] LinearMap.ker G.d) := hfree
  let : Module.Free A (A ⊗[R] Γ(M, ⊤)) := Module.Free.of_equiv (eΓ.baseChange R A _ _)
  have hsections (S : Type u) [CommRing S] [Algebra R S] [Algebra A S] [IsScalarTower R A S] :=
    OModulePresheaf.exists_sectionsBaseChangeEquiv_of_bijective_ker f 𝒰 M hM.exists_trivialization S
      (TwoChartCech.bijective_kerBaseChangeHom_of_transfer G.d d ι0 ι1 comm S (hker S) (hbc S) hMap)
  obtain ⟨eA, heA⟩ := hsections A
  refine ⟨r, hr, Module.Finite.equiv eA, Module.Free.of_equiv eA, eA, heA, ?_⟩
  intro S _ _ _ _ πS MS hS
  obtain ⟨eS, heS⟩ := hsections S
  let cancel := TensorProduct.AlgebraTensorModule.cancelBaseChange R A S S Γ(M, ⊤)
  let e := (eA.symm.baseChange A S _ _).trans (cancel.trans eS)
  refine ⟨e, ?_⟩
  intro s a m
  change eS (cancel ((eA.symm.baseChange A S _ _) (s ⊗ₜ[A] eA (a ⊗ₜ[R] m)))) =
    (a • s) • (show Γ(MS, ⊤) from Scheme.Modules.pullbackLocalSection πS m)
  have ht : (eA.symm.baseChange A S _ _) (s ⊗ₜ[A] eA (a ⊗ₜ[R] m)) =
      s ⊗ₜ[A] (a ⊗ₜ[R] m) := by
    rw [LinearEquiv.baseChange_tmul, LinearEquiv.symm_apply_apply]
  rw [ht]
  exact heS (a • s) m

end AlgebraicCurves.Cohomology

end

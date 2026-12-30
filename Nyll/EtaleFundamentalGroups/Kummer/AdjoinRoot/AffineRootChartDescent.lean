/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.Kummer.AdjoinRoot.SmoothBaseChange
public import Nyll.EtaleFundamentalGroups.StrictHenselian.GeometricStalkTensorDescent
public import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
public import Mathlib.RingTheory.TensorProduct.Pi

/-! # Descent of a finite product of radical charts to an affine étale neighborhood -/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory Polynomial
open scoped TensorProduct

namespace EtaleFundamentalGroups.Kummer

universe u

/-- A decomposition into finitely many roots of the given coordinate on
the actual geometric stalk already exists on an affine pointed étale
neighborhood, with the same exponents and the same coordinate. -/
theorem geometricStalk_exists_affine_rootCharts
    {R Ω N : Type u} [CommRing R] [IsNoetherianRing R] [Field Ω] [IsSepClosed Ω]
    [CommRing N] [Algebra R N] [Algebra.FinitePresentation R N]
    (φ : R →+* Ω) (a : R) {I : Type u} [Finite I] (m : I → ℕ) (hm : ∀ i, 0 < m i) :
    let H := StrictHenselian.geometricStalk (Spec.map (CommRingCat.ofHom φ))
    let : Algebra R H := (StrictHenselian.geometricStalkStructureMap φ).toAlgebra
    Nonempty ((H ⊗[R] N) ≃ₐ[H] ((i : I) → AdjoinRoot (X ^ m i - C (algebraMap R H a)))) →
    ∃ (V : (Spec (CommRingCat.of R)).Etale)
      (_ : (Scheme.pointSmallEtale (Spec.map (CommRingCat.ofHom φ))).fiber.obj V),
      IsAffine V.left ∧
      let A := Γ(V.left, ⊤)
      let : Algebra R A := (((Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫ V.hom.appTop).hom).toAlgebra
      Nonempty ((A ⊗[R] N) ≃ₐ[A] ((i : I) → AdjoinRoot (X ^ m i - C (algebraMap R A a)))) := by
  classical
  intro H hRH
  rintro ⟨e⟩
  let : Fintype I := Fintype.ofFinite I
  let C₀ (i : I) := AdjoinRoot (X ^ m i - C a)
  let : ∀ i : I, Module.Finite R (C₀ i) := fun i ↦
    @AlgebraicGeometry.standardTamelyRamifiedAlgebra_finite _ _ a _ ⟨(hm i).ne'⟩
  let P := (i : I) → C₀ i
  let : Module.Finite R P := inferInstanceAs (Module.Finite R ((i : I) → C₀ i))
  let : Algebra.FinitePresentation R P := Algebra.FinitePresentation.of_finiteType.mp inferInstance
  let charts (S : Type u) [CommRing S] [Algebra R S] :
      (S ⊗[R] P) ≃ₐ[S] ((i : I) → AdjoinRoot (X ^ m i - C (algebraMap R S a))) :=
    (Algebra.TensorProduct.piRight R S S C₀).trans
      (AlgEquiv.piCongrRight fun i ↦ rootBaseChangeAlgEquiv R S (m i) a)
  obtain ⟨V, v, hV, ⟨f⟩⟩ :=
    StrictHenselian.geometricStalk_exists_affine_tensorProduct_algEquiv φ
      ⟨e.trans (charts H).symm⟩
  let A := Γ(V.left, ⊤)
  let : Algebra R A := (((Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫ V.hom.appTop).hom).toAlgebra
  exact ⟨V, v, hV, ⟨f.trans (charts A)⟩⟩

end EtaleFundamentalGroups.Kummer

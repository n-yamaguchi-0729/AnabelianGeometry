/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Divisors.Correspondences.Correspondences
public import Nyll.AlgebraicCurves.Divisors.Maps.Semilinear
public import Nyll.AlgebraicCurves.Divisors.Maps.MapComposition
public import Nyll.AlgebraicCurves.Divisors.Correspondences.CorrespondenceFibers
public import Nyll.AlgebraicCurves.Divisors.ClassGroup.ClassGroup
public import Nyll.AlgebraicCurves.Divisors.Semilinear.Pic0CorrespondenceSwapSmul

/-! # Transporting correspondences by squares of field embeddings -/

@[expose] public section

open AlgebraicCurve

namespace AlgebraicCurves.Divisors.Proofs.Divisor_pullbackAlong_algEquiv_eq_ofAlgAut_smul.AutPull

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

theorem restrictAlong_algEquiv (σ : F ≃ₐ[K] F) (hσ : (σ : F →ₐ[K] F).toRingHom.IsIntegral)
    (w : Place K F) :
    w.restrictAlong (σ : F →ₐ[K] F) hσ = (SemilinearAut.ofAlgAut σ)⁻¹ • w := by
  have idInt : (AlgHom.id K F).toRingHom.IsIntegral :=
    RingHom.isIntegral_of_surjective _ (fun x => ⟨x, rfl⟩)
  have fixed : w.restrictAlong (AlgHom.id K F) idInt = w :=
    Place.ext (SetLike.ext fun _ => Iff.rfl)
  have eq := SemilinearAut.restriction_square (g := SemilinearAut.ofAlgAut σ)
    (h := 1) hσ idInt (fun x => one_smul (SemilinearAut K F) (σ x)) w
  rw [one_smul, fixed] at eq
  apply MulAction.injective (SemilinearAut.ofAlgAut σ)
  dsimp only
  rw [smul_inv_smul]
  exact eq.symm

theorem ramificationIndexAlong_algEquiv [HasPrincipalDivisors K F] (σ : F ≃ₐ[K] F)
    (hσ : (σ : F →ₐ[K] F).toRingHom.IsIntegral) (w : Place K F) :
    Place.ramificationIndexAlong (σ : F →ₐ[K] F) w = 1 := by
  obtain ⟨z, hz⟩ := w.exists_ord_eq_one
  obtain ⟨x, hx⟩ := σ.surjective z
  let : Algebra F F := algebraAlong (σ : F →ₐ[K] F)
  have : Algebra.IsIntegral F F := isIntegral_along _ hσ
  exact w.ramificationIndex_eq_one_of_ord_algebraMap_eq_one (t := x)
    ((congrArg w.ord hx).trans hz)

end AlgebraicCurves.Divisors.Proofs.Divisor_pullbackAlong_algEquiv_eq_ofAlgAut_smul.AutPull

namespace AlgebraicCurve.Divisor

open AlgebraicCurves.Divisors.Proofs.Divisor_pullbackAlong_algEquiv_eq_ofAlgAut_smul.AutPull in
theorem pullbackAlong_algEquiv_eq_ofAlgAut_smul {K F : Type*} [Field
  K] [Field F] [Algebra K F] [AlgebraicCurve.HasPrincipalDivisors K F]
    (σ : F ≃ₐ[K] F) (hσ : (σ : F →ₐ[K] F).toRingHom.IsIntegral) (D : AlgebraicCurve.Divisor K F) :
    AlgebraicCurve.Divisor.pullbackAlong (σ : F →ₐ[K] F) hσ D =
      AlgebraicCurve.SemilinearAut.ofAlgAut σ • D := by
  apply Finsupp.ext
  intro p
  simp only [pullbackAlong_apply, ramificationIndexAlong_algEquiv σ hσ, Nat.cast_one,
    one_mul, restrictAlong_algEquiv, SemilinearAut.divisor_smul_apply]

theorem ofAlgAut_smul_correspondence_eq_correspondence_ofAlgAut_smul_of_comp_eq_comp
    {K F F' : Type*} [Field K] [Field F] [Field F'] [Algebra K F] [Algebra K F']
    [HasPrincipalDivisors K F] [HasPrincipalDivisors K F']
    (φ ψ : F →ₐ[K] F') (hφ : φ.toRingHom.IsIntegral) (hψ : ψ.toRingHom.IsIntegral)
    (g : F' ≃ₐ[K] F') (s t : F ≃ₐ[K] F)
    (h1 : (g : F' →ₐ[K] F').comp ψ = φ.comp (s : F →ₐ[K] F))
    (h2 : (g : F' →ₐ[K] F').comp φ = ψ.comp (t : F →ₐ[K] F))
    (D : Divisor K F) :
    SemilinearAut.ofAlgAut s • Divisor.correspondence φ ψ hφ hψ D =
      Divisor.correspondence ψ φ hψ hφ (SemilinearAut.ofAlgAut t • D) := by
  have sq₁ (x : F) : SemilinearAut.ofAlgAut g • ψ x = φ (SemilinearAut.ofAlgAut s • x) :=
    DFunLike.congr_fun h1 x
  have sq₂ (x : F) : SemilinearAut.ofAlgAut g • φ x = ψ (SemilinearAut.ofAlgAut t • x) :=
    DFunLike.congr_fun h2 x
  rw [correspondence_apply, correspondence_apply, SemilinearAut.pull_square
    (g := SemilinearAut.ofAlgAut t) (h := SemilinearAut.ofAlgAut g) hφ hψ sq₂,
    SemilinearAut.push_square (g := SemilinearAut.ofAlgAut s)
      (h := SemilinearAut.ofAlgAut g) hψ hφ sq₁]

theorem smul_mem_support_correspondence_single_smul_of_mem_support_of_comp_eq
    {K F F' : Type*} [Field K] [Field F] [Field F'] [Algebra K F] [Algebra K F']
    [HasPrincipalDivisors K F] [HasPrincipalDivisors K F']
    (φ ψ : F →ₐ[K] F') (hφ : φ.toRingHom.IsIntegral) (hψ : ψ.toRingHom.IsIntegral)
    (hfφ : FiniteAlong K φ) (hfψ : FiniteAlong K ψ)
    (W : F' ≃ₐ[K] F') (τ₁ τ₂ : F ≃ₐ[K] F)
    (hWφ : ∀ x : F, W (φ x) = ψ (τ₁ x)) (hWψ : ∀ x : F, W (ψ x) = φ (τ₂ x))
    (P Q : AlgebraicCurve.Place K F)
    (hQ : Q ∈ (Divisor.correspondence φ ψ hφ hψ (Finsupp.single P 1)).support) :
    SemilinearAut.ofAlgAut τ₁ • P ∈
      (Divisor.correspondence φ ψ hφ hψ (Finsupp.single (SemilinearAut.ofAlgAut τ₂ • Q) 1)).support
        := by
  obtain ⟨R, r, s⟩ :=
    (mem_support_correspondence_single_iff_exists_and_iff_mem_support_correspondence_single
      φ ψ hφ hψ hfφ hfψ P Q).1.mp hQ
  apply (mem_support_correspondence_single_iff_exists_and_iff_mem_support_correspondence_single
    φ ψ hφ hψ hfφ hfψ _ _).1.mpr
  refine ⟨SemilinearAut.ofAlgAut W • R, ?_, ?_⟩
  · exact (SemilinearAut.restriction_square (g := SemilinearAut.ofAlgAut τ₂)
      (h := SemilinearAut.ofAlgAut W) hψ hφ hWψ R).trans
      (congrArg (SemilinearAut.ofAlgAut τ₂ • ·) s)
  · exact (SemilinearAut.restriction_square (g := SemilinearAut.ofAlgAut τ₁)
      (h := SemilinearAut.ofAlgAut W) hφ hψ hWφ R).trans
      (congrArg (SemilinearAut.ofAlgAut τ₁ • ·) r)

end AlgebraicCurve.Divisor

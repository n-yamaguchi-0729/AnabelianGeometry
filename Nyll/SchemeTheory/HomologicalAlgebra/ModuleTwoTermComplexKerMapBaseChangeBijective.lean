/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.Cohomology.Cech.TwoChartCech
public import Nyll.SchemeTheory.Cohomology.Sheaves.CoherentBaseChange
import Mathlib.LinearAlgebra.Basis.Prod
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.LinearAlgebra.TensorProduct.Prod
import Mathlib.RingTheory.Finiteness.Projective
import Nyll.SchemeTheory.HomologicalAlgebra.ModuleProjectiveComplexQuasiIso
import Nyll.SchemeTheory.HomologicalAlgebra.ModuleQuasiIsoBaseChange

/-!
# Universal finite free models for the degree-zero kernel

Choose a finite projective replacement of the bounded flat complex. The degree-zero
kernel comparison survives every base change by the bounded flat-complex theorem.
Realize its first two terms as retracts of finite free modules and use the complementary
projection in degree zero to select the original kernel.
-/

@[expose] public section

open scoped TensorProduct

universe u

theorem TwoChartCech.exists_free_kernel_model
    {R K₀ K₁ C₀ C₁ : Type u} [CommRing R]
    [AddCommGroup K₀] [Module R K₀] [Module.Finite R K₀] [Module.Projective R K₀]
    [AddCommGroup K₁] [Module R K₁] [Module.Finite R K₁] [Module.Projective R K₁]
    [AddCommGroup C₀] [Module R C₀] [AddCommGroup C₁] [Module R C₁]
    (δ : K₀ →ₗ[R] K₁) (d : C₀ →ₗ[R] C₁) (φ₀ : K₀ →ₗ[R] C₀) (φ₁ : K₁ →ₗ[R] C₁)
    (comm : d ∘ₗ φ₀ = φ₁ ∘ₗ δ)
    (hkernel : ∀ (A : Type u) [CommRing A] [Algebra R A],
      Function.Bijective (TwoChartCech.kerMapBaseChange δ d φ₀ φ₁ comm A)) :
    ∃ (G : CoherentBaseChange.TwoTermComplex.{u, u} R) (ι₀ : G.C0 →ₗ[R] C₀) (ι₁ : G.C1 →ₗ[R] C₁)
      (comm : d ∘ₗ ι₀ = ι₁ ∘ₗ G.d),
      ∀ (A : Type u) [CommRing A] [Algebra R A],
        Function.Bijective (TwoChartCech.kerMapBaseChange G.d d ι₀ ι₁ comm A) := by
  obtain ⟨m, p₀, s₀, _, _, hp₀⟩ := Module.Finite.exists_comp_eq_id_of_projective R K₀
  obtain ⟨n, p₁, s₁, _, _, hp₁⟩ := Module.Finite.exists_comp_eq_id_of_projective R K₁
  let F₀ := Fin m → R
  let F₁ := Fin n → R
  let a : F₀ →ₗ[R] F₁ := s₁ ∘ₗ δ ∘ₗ p₀
  let b : F₀ →ₗ[R] F₀ := LinearMap.id - s₀ ∘ₗ p₀
  let G : CoherentBaseChange.TwoTermComplex R :=
    { C0 := F₀
      C1 := F₁ × F₀
      d := a.prod b }
  let ι₀ : G.C0 →ₗ[R] C₀ := φ₀ ∘ₗ p₀
  let ι₁ : G.C1 →ₗ[R] C₁ := φ₁ ∘ₗ p₁ ∘ₗ LinearMap.fst R F₁ F₀
  have hcomm : d ∘ₗ ι₀ = ι₁ ∘ₗ G.d := by
    apply LinearMap.ext
    intro x
    change d (φ₀ (p₀ x)) = φ₁ (p₁ (s₁ (δ (p₀ x))))
    rw [show p₁ (s₁ (δ (p₀ x))) = δ (p₀ x) from LinearMap.congr_fun hp₁ _]
    exact LinearMap.congr_fun comm (p₀ x)
  refine ⟨G, ι₀, ι₁, hcomm, ?_⟩
  intro A _ _
  have hsplit₀ : p₀.baseChange A ∘ₗ s₀.baseChange A = LinearMap.id := by
    rw [← LinearMap.baseChange_comp, hp₀, LinearMap.baseChange_id]
  have hsplit₁ : p₁.baseChange A ∘ₗ s₁.baseChange A = LinearMap.id := by
    rw [← LinearMap.baseChange_comp, hp₁, LinearMap.baseChange_id]
  have hs₁ : Function.Injective (s₁.baseChange A) :=
    LinearMap.injective_of_comp_eq_id _ _ hsplit₁
  let e := TensorProduct.prodRight R A A F₁ F₀
  have hprod : e.toLinearMap ∘ₗ G.d.baseChange A = (a.baseChange A).prod (b.baseChange A) :=
    TensorProduct.AlgebraTensorModule.ext fun _ _ ↦ rfl
  have hker (x : A ⊗[R] F₀) :
      G.d.baseChange A x = 0 ↔ δ.baseChange A (p₀.baseChange A x) = 0 ∧
        s₀.baseChange A (p₀.baseChange A x) = x := by
    have heq : e (G.d.baseChange A x) =
        (s₁.baseChange A (δ.baseChange A (p₀.baseChange A x)),
          x - s₀.baseChange A (p₀.baseChange A x)) := by
      calc
        _ = (a.baseChange A x, b.baseChange A x) := LinearMap.congr_fun hprod x
        _ = _ := by simp only [a, b, LinearMap.baseChange_comp, LinearMap.baseChange_sub,
          LinearMap.baseChange_id, LinearMap.sub_apply, LinearMap.comp_apply,
          LinearMap.id_apply]
    constructor
    · intro hx
      rw [hx, map_zero] at heq
      have hδ : s₁.baseChange A (δ.baseChange A (p₀.baseChange A x)) = 0 :=
        (congrArg Prod.fst heq).symm
      have hfix : x - s₀.baseChange A (p₀.baseChange A x) = 0 :=
        (congrArg Prod.snd heq).symm
      exact ⟨hs₁ (hδ.trans (map_zero _).symm), (sub_eq_zero.mp hfix).symm⟩
    · rintro ⟨hx, hfix⟩
      apply e.injective
      rw [heq, hx, map_zero, hfix, sub_self, map_zero]
      rfl
  have hι₀ : ι₀.baseChange A = φ₀.baseChange A ∘ₗ p₀.baseChange A := by
    unfold ι₀
    rw [LinearMap.baseChange_comp]
  let k := TwoChartCech.kerMapBaseChange δ d φ₀ φ₁ comm A
  have hk : Function.Bijective k := hkernel A
  constructor
  · intro x y hxy
    have hx := (hker x.val).mp (LinearMap.mem_ker.mp x.property)
    have hy := (hker y.val).mp (LinearMap.mem_ker.mp y.property)
    have hxy' : ι₀.baseChange A x.val = ι₀.baseChange A y.val := congrArg Subtype.val hxy
    rw [hι₀, LinearMap.comp_apply, LinearMap.comp_apply] at hxy'
    have hp : (⟨p₀.baseChange A x.val, LinearMap.mem_ker.mpr hx.1⟩ :
        LinearMap.ker (δ.baseChange A)) = ⟨p₀.baseChange A y.val, LinearMap.mem_ker.mpr hy.1⟩ :=
      hk.1 (Subtype.ext hxy')
    exact Subtype.ext (hx.2.symm.trans
      ((congrArg (s₀.baseChange A) (congrArg Subtype.val hp)).trans hy.2))
  · intro y
    obtain ⟨x, hx⟩ := hk.2 y
    have hs : p₀.baseChange A (s₀.baseChange A x.val) = x.val := LinearMap.congr_fun hsplit₀ _
    refine ⟨⟨s₀.baseChange A x.val, LinearMap.mem_ker.mpr ((hker _).mpr ?_)⟩, ?_⟩
    · rw [hs]
      exact ⟨LinearMap.mem_ker.mp x.property, rfl⟩
    · apply Subtype.ext
      change ι₀.baseChange A (s₀.baseChange A x.val) = y.val
      rw [hι₀, LinearMap.comp_apply, hs]
      exact congrArg Subtype.val hx

/-- The degree-zero kernel of a bounded flat complex with finite cohomology has a finite
free two-term model compatible with arbitrary base change. -/
theorem Module.exists_twoTermComplex_kerMapBaseChange_bijective_of_flat_complex
    (R : Type u) [CommRing R] [IsNoetherianRing R]
    (C : ℕ → Type u) [∀ i, AddCommGroup (C i)] [∀ i, Module R (C i)] [∀ i, Module.Flat R (C i)]
    (d : ∀ i, C i →ₗ[R] C (i + 1)) (hdd : ∀ i, d (i + 1) ∘ₗ d i = 0)
    (n : ℕ) (hbdd : ∀ i, n < i → Subsingleton (C i))
    (hfin0 : Module.Finite R (LinearMap.ker (d 0)))
    (hfin : ∀ i, Module.Finite R
      (LinearMap.ker (d (i + 1)) ⧸ (LinearMap.range (d i)).comap (LinearMap.ker (d (i +
        1))).subtype)) :
    ∃ (G : CoherentBaseChange.TwoTermComplex.{u, u} R) (ι0 : G.C0 →ₗ[R] C 0) (ι1 : G.C1 →ₗ[R] C 1)
      (comm : d 0 ∘ₗ ι0 = ι1 ∘ₗ G.d),
      ∀ (A : Type u) [CommRing A] [Algebra R A],
        Function.Bijective (TwoChartCech.kerMapBaseChange G.d (d 0) ι0 ι1 comm A) := by
  obtain ⟨K, _, _, _, _, δ, hδδ, hKbdd, φ, hφ, h0inj, h0surj, hinj, hsurj⟩ :=
    Module.exists_projective_complex_quasiIso_of_flat_complex R C d hdd n hbdd hfin0 hfin
  have : ∀ i, Module.Flat R (K i) := fun i ↦ inferInstance
  apply TwoChartCech.exists_free_kernel_model (δ 0) (d 0) (φ 0) (φ 1) (hφ 0)
  intro A _ _
  obtain ⟨hInj, hSurj, _, _⟩ := Module.quasiIso_baseChange_of_quasiIso_of_flat R K δ hδδ C d hdd
    n hKbdd hbdd φ hφ h0inj h0surj hinj hsurj A
  constructor
  · intro x y hxy
    have hφxy : (φ 0).baseChange A x.val = (φ 0).baseChange A y.val := congrArg Subtype.val hxy
    apply Subtype.ext
    apply sub_eq_zero.mp
    apply hInj
    · rw [map_sub, LinearMap.mem_ker.mp x.property, LinearMap.mem_ker.mp y.property, sub_zero]
    · rw [map_sub, hφxy, sub_self]
  · intro y
    obtain ⟨x, hx, hxy⟩ := hSurj y.val (LinearMap.mem_ker.mp y.property)
    exact ⟨⟨x, LinearMap.mem_ker.mpr hx⟩, Subtype.ext hxy⟩

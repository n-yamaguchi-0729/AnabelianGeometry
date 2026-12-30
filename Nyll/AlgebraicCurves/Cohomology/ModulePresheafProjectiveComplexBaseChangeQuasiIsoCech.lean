/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module



public import Nyll.AlgebraicCurves.Geometry.Schemes.Covers.OrderedAffineCoverComap
public import Nyll.SchemeTheory.Cohomology.Sheaves.ModuleSheafPresheaf
public import Nyll.AlgebraicCurves.Cohomology.Sheaves.Complexes.FlatCochainModules
public import Nyll.AlgebraicCurves.Cohomology.Cech.Comparison.FiniteModules
public import Nyll.SchemeTheory.Cohomology.Cech.OrderedAffineCoverCech
public import Nyll.AlgebraicCurves.Cohomology.Sheaves.BaseChange.CochainBaseChangeEquiv
public import Nyll.SchemeTheory.HomologicalAlgebra.ModuleProjectiveComplexQuasiIso
public import Nyll.SchemeTheory.HomologicalAlgebra.ModuleQuasiIsoBaseChange

/-!
# A single projective model for all affine base changes

Transport cycles by lifting the target element through a degreewise equivalence.
The cochain boundary criterion then transports exactness in both directions.
-/

public section

open AlgebraicGeometry.Scheme.Modules (toOModulePresheaf)

section ProofImplementation

namespace AlgebraicCurves.Cohomology.Proofs.ProjectiveCechBaseChange
universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TensorProduct

noncomputable section

namespace S32F2

section Transport

variable {A : Type u} [CommRing A]
  {K : ℕ → Type u} [∀ i, AddCommGroup (K i)] [∀ i, Module A (K i)]
  {P : ℕ → Type u} [∀ i, AddCommGroup (P i)] [∀ i, Module A (P i)]
  {Q : ℕ → Type u} [∀ i, AddCommGroup (Q i)] [∀ i, Module A (Q i)]
  (δ : ∀ i, K i →ₗ[A] K (i + 1)) (dP : ∀ i, P i →ₗ[A] P (i + 1)) (dQ : ∀ i, Q i →ₗ[A] Q (i + 1))
  (ψ : ∀ i, K i →ₗ[A] P i) (E : ∀ i, P i ≃ₗ[A] Q i)

lemma E_dP (hE : ∀ i, (E (i + 1)).toLinearMap ∘ₗ dP i = dQ i ∘ₗ (E i).toLinearMap) (i : ℕ) (x : P
  i) :
    E (i + 1) (dP i x) = dQ i (E i x) := by
  exact LinearMap.congr_fun (hE i) x

lemma Esymm_dQ (hE : ∀ i, (E (i + 1)).toLinearMap ∘ₗ dP i = dQ i ∘ₗ (E i).toLinearMap) (i : ℕ) (y :
  Q i) :
    (E (i + 1)).symm (dQ i y) = dP i ((E i).symm y) := by
  obtain ⟨x, rfl⟩ := (E i).surjective y
  rw [← E_dP dP dQ E hE, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]

lemma transport_comm (hE : ∀ i, (E (i + 1)).toLinearMap ∘ₗ dP i = dQ i ∘ₗ (E i).toLinearMap)
    (hψ : ∀ i, dP i ∘ₗ ψ i = ψ (i + 1) ∘ₗ δ i) (i : ℕ) :
    ((E (i + 1)).toLinearMap ∘ₗ ψ (i + 1)) ∘ₗ δ i = dQ i ∘ₗ ((E i).toLinearMap ∘ₗ ψ i) := by
  apply LinearMap.ext
  intro x
  change E (i + 1) (ψ (i + 1) (δ i x)) = dQ i (E i (ψ i x))
  exact (congrArg (E (i + 1)) (LinearMap.congr_fun (hψ i) x).symm).trans
    (E_dP dP dQ E hE i (ψ i x))

lemma transport_h0inj
    (h0inj : ∀ x : K 0, δ 0 x = 0 → ψ 0 x = 0 → x = 0) (x : K 0) (hx : δ 0 x = 0)
    (hx' : ((E 0).toLinearMap ∘ₗ ψ 0) x = 0) : x = 0 := by
  exact h0inj x hx ((E 0).injective (hx'.trans (map_zero (E 0)).symm))

private theorem liftCycle
    (hE : ∀ i, (E (i + 1)).toLinearMap ∘ₗ dP i = dQ i ∘ₗ (E i).toLinearMap)
    (i : ℕ) (y : Q i) (hy : dQ i y = 0) : ∃ z, dP i z = 0 ∧ E i z = y := by
  obtain ⟨z, rfl⟩ := (E i).surjective y
  refine ⟨z, (E (i + 1)).map_eq_zero_iff.mp ?_, rfl⟩
  exact (E_dP dP dQ E hE i z).trans hy

lemma transport_h0surj (hE : ∀ i, (E (i + 1)).toLinearMap ∘ₗ dP i = dQ i ∘ₗ (E i).toLinearMap)
    (h0surj : ∀ y : P 0, dP 0 y = 0 → ∃ x : K 0, δ 0 x = 0 ∧ ψ 0 x = y) (y : Q 0) (hy : dQ 0 y = 0)
      :
    ∃ x : K 0, δ 0 x = 0 ∧ ((E 0).toLinearMap ∘ₗ ψ 0) x = y := by
  obtain ⟨z, hz, rfl⟩ := liftCycle dP dQ E hE 0 y hy
  obtain ⟨x, hx, rfl⟩ := h0surj z hz
  exact ⟨x, hx, rfl⟩

lemma transport_hinj (hE : ∀ i, (E (i + 1)).toLinearMap ∘ₗ dP i = dQ i ∘ₗ (E i).toLinearMap) (i : ℕ)
    (hinj : ∀ x : K (i + 1), δ (i + 1) x = 0 → ψ (i + 1) x ∈ LinearMap.range (dP i) → x ∈
      LinearMap.range (δ i))
    (x : K (i + 1)) (hx : δ (i + 1) x = 0)
    (hx' : ((E (i + 1)).toLinearMap ∘ₗ ψ (i + 1)) x ∈ LinearMap.range (dQ i)) : x ∈ LinearMap.range
      (δ i) := by
  exact hinj x hx ((LinearEquiv.cochain_boundary_iff dP dQ E
    (E_dP dP dQ E hE) i (ψ (i + 1) x)).mpr hx')

lemma transport_hsurj (hE : ∀ i, (E (i + 1)).toLinearMap ∘ₗ dP i = dQ i ∘ₗ (E i).toLinearMap) (i :
  ℕ)
    (hsurj : ∀ y : P (i + 1), dP (i + 1) y = 0 →
      ∃ x : K (i + 1), δ (i + 1) x = 0 ∧ ψ (i + 1) x - y ∈ LinearMap.range (dP i))
    (y : Q (i + 1)) (hy : dQ (i + 1) y = 0) :
    ∃ x : K (i + 1), δ (i + 1) x = 0 ∧ ((E (i + 1)).toLinearMap ∘ₗ ψ (i + 1)) x - y ∈
      LinearMap.range (dQ i) := by
  obtain ⟨z, hz, rfl⟩ := liftCycle dP dQ E hE (i + 1) y hy
  obtain ⟨x, hx, boundary⟩ := hsurj z hz
  have image := (LinearEquiv.cochain_boundary_iff dP dQ E
    (E_dP dP dQ E hE) i _).mp boundary
  rw [map_sub] at image
  exact ⟨x, hx, image⟩

end Transport

end S32F2
end
end AlgebraicCurves.Cohomology.Proofs.ProjectiveCechBaseChange

namespace AlgebraicGeometry.OModulePresheaf
noncomputable section

open _root_.AlgebraicCurves.Cohomology.Proofs.ProjectiveCechBaseChange
universe u
open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.AlgebraicGeometry
  _root_.TensorProduct


theorem exists_projective_complex_forall_baseChange_quasiIso_cech_of_locallyTrivial
    {R : Type u} [CommRing R] [IsNoetherianRing R] {X : Scheme.{u}} (π : X ⟶ Spec (.of R))
    [IsProper π] [Flat π] (M : X.Modules)
    (htriv : ∀ x : X, ∃ (U : X.Opens), x ∈ U ∧
      Nonempty ((Scheme.Modules.pullback U.ι).obj M ≅ SheafOfModules.unit U.toScheme.ringCatSheaf))
    (𝒰 : X.OrderedAffineCover) (n : ℕ) (hn : Fintype.card 𝒰.ι ≤ n + 1) :
    ∃ (K : ℕ → Type u) (_ : ∀ i, AddCommGroup (K i)) (_ : ∀ i, Module R (K i))
      (_ : ∀ i, Module.Finite R (K i)) (_ : ∀ i, Module.Projective R (K i))
      (δ : ∀ i, K i →ₗ[R] K (i + 1)) (_ : ∀ i, δ (i + 1) ∘ₗ δ i = 0) (_ : ∀ i, n < i → Subsingleton
        (K i))
      (φ : ∀ i, K i →ₗ[R] (toOModulePresheaf π M).cochain 𝒰 i)
      (_ : ∀ i, (toOModulePresheaf π M).d 𝒰 i ∘ₗ φ i = φ (i + 1) ∘ₗ δ i)
      (Θ : ∀ (A : Type u) [CommRing A] [Algebra R A] (i : ℕ), A ⊗[R] K i →ₗ[A]
        (toOModulePresheaf (Limits.pullback.snd π (Scheme.TwoAffineOpenCover.specMap R A))
          ((Scheme.Modules.pullback
            (Limits.pullback.fst π (Scheme.TwoAffineOpenCover.specMap R A))).obj M)).cochain
              (𝒰.baseChange π A) i),
      ∀ (A : Type u) [CommRing A] [Algebra R A],
        (∀ i : ℕ, Θ A (i + 1) ∘ₗ (δ i).baseChange A
          = (toOModulePresheaf (Limits.pullback.snd π (Scheme.TwoAffineOpenCover.specMap R
            A))
              ((Scheme.Modules.pullback
                (Limits.pullback.fst π (Scheme.TwoAffineOpenCover.specMap R A))).obj M)).d
                  (𝒰.baseChange π A) i
            ∘ₗ Θ A i) ∧
        (∀ (i : ℕ) (a : A) (k : K i) (s : 𝒰.Idx i),
          Θ A i (a ⊗ₜ[R] k) s
            = a • (toOModulePresheaf (Limits.pullback.snd π
              (Scheme.TwoAffineOpenCover.specMap R A))
                ((Scheme.Modules.pullback
                  (Limits.pullback.fst π (Scheme.TwoAffineOpenCover.specMap R A))).obj M)).res
                ((𝒰.baseChange_inter π A s).le)
                ((((Scheme.Modules.pullbackPushforwardAdjunction
                  (Limits.pullback.fst π (Scheme.TwoAffineOpenCover.specMap R A))).unit.app M).app
                  (𝒰.inter s)).hom (φ i k s))) ∧
        (∀ x : A ⊗[R] K 0, (δ 0).baseChange A x = 0 → Θ A 0 x = 0 → x = 0) ∧
        (∀ y : (toOModulePresheaf (Limits.pullback.snd π (Scheme.TwoAffineOpenCover.specMap
          R A))
            ((Scheme.Modules.pullback
              (Limits.pullback.fst π (Scheme.TwoAffineOpenCover.specMap R A))).obj M)).cochain
                (𝒰.baseChange π A) 0,
          (toOModulePresheaf (Limits.pullback.snd π (Scheme.TwoAffineOpenCover.specMap R A))
            ((Scheme.Modules.pullback
              (Limits.pullback.fst π (Scheme.TwoAffineOpenCover.specMap R A))).obj M)).d
                (𝒰.baseChange π A) 0 y = 0 →
          ∃ x : A ⊗[R] K 0, (δ 0).baseChange A x = 0 ∧ Θ A 0 x = y) ∧
        (∀ (i : ℕ) (x : A ⊗[R] K (i + 1)), (δ (i + 1)).baseChange A x = 0 →
          Θ A (i + 1) x ∈ LinearMap.range
            ((toOModulePresheaf (Limits.pullback.snd π (Scheme.TwoAffineOpenCover.specMap R
              A))
              ((Scheme.Modules.pullback
                (Limits.pullback.fst π (Scheme.TwoAffineOpenCover.specMap R A))).obj M)).d
                  (𝒰.baseChange π A) i) →
          x ∈ LinearMap.range ((δ i).baseChange A)) ∧
        (∀ (i : ℕ) (y : (toOModulePresheaf (Limits.pullback.snd π
          (Scheme.TwoAffineOpenCover.specMap R A))
            ((Scheme.Modules.pullback
              (Limits.pullback.fst π (Scheme.TwoAffineOpenCover.specMap R A))).obj M)).cochain
                (𝒰.baseChange π A) (i + 1)),
          (toOModulePresheaf (Limits.pullback.snd π (Scheme.TwoAffineOpenCover.specMap R A))
            ((Scheme.Modules.pullback
              (Limits.pullback.fst π (Scheme.TwoAffineOpenCover.specMap R A))).obj M)).d
                (𝒰.baseChange π A) (i + 1) y = 0 →
          ∃ x : A ⊗[R] K (i + 1), (δ (i + 1)).baseChange A x = 0 ∧
            Θ A (i + 1) x - y ∈ LinearMap.range
              ((toOModulePresheaf (Limits.pullback.snd π (Scheme.TwoAffineOpenCover.specMap
                R A))
                ((Scheme.Modules.pullback
                  (Limits.pullback.fst π (Scheme.TwoAffineOpenCover.specMap R A))).obj M)).d
                    (𝒰.baseChange π A) i)) := by
  let F := toOModulePresheaf π M
  let : ∀ i, Module.Flat R (F.cochain 𝒰 i) :=
    flat_cochain_ofModules_of_locallyTrivial π M htriv 𝒰
  have bounded (i : ℕ) (hi : n < i) : Subsingleton (F.cochain 𝒰 i) :=
    F.subsingleton_cochain_of_card_le 𝒰 (hn.trans hi)
  obtain ⟨finite₀, finite⟩ := cechFinite_ofModules_of_locallyTrivial π M htriv 𝒰
  obtain ⟨K, groups, modules, fg, proj, δ, square, bound, φ, comm, inj₀, surj₀, inj, surj⟩ :=
    Module.exists_projective_complex_quasiIso_of_flat_complex R (F.cochain 𝒰)
      (F.d 𝒰) (F.d_comp_d 𝒰) n bounded finite₀ finite
  let change := fun (A : Type u) [CommRing A] [Algebra R A] =>
    exists_cochain_baseChange_equiv_of_locallyTrivial π 𝒰 M htriv A
  refine ⟨K, groups, modules, fg, proj, δ, square, bound, φ, comm,
    fun A _ _ i => ((change A).choose i).toLinearMap.comp ((φ i).baseChange A), ?_⟩
  intro A _ _
  let E := (change A).choose
  obtain ⟨chain, pure⟩ := (change A).choose_spec
  let source := fun j => (δ j).baseChange A
  let target := fun j => (F.d 𝒰 j).baseChange A
  let mapA := fun j => (φ j).baseChange A
  have natural (j : ℕ) : target j ∘ₗ mapA j = mapA (j + 1) ∘ₗ source j := by
    dsimp only [target, mapA, source]
    rw [← LinearMap.baseChange_comp, comm, LinearMap.baseChange_comp]
  obtain ⟨a, b, c, d⟩ :=
    Module.quasiIso_baseChange_of_quasiIso_of_flat R K δ square (F.cochain 𝒰)
      (F.d 𝒰) (F.d_comp_d 𝒰) n bound bounded φ comm inj₀ surj₀ inj surj A
  refine ⟨S32F2.transport_comm source target _ mapA E chain natural, ?_,
    S32F2.transport_h0inj source mapA E a,
    S32F2.transport_h0surj source target _ mapA E chain b,
    fun j => S32F2.transport_hinj source target _ mapA E chain j (c j),
    fun j => S32F2.transport_hsurj source target _ mapA E chain j (d j)⟩
  intro i r k s
  rw [LinearMap.comp_apply, LinearMap.baseChange_tmul]
  exact pure i r (φ i k) s

end
end AlgebraicGeometry.OModulePresheaf
end ProofImplementation

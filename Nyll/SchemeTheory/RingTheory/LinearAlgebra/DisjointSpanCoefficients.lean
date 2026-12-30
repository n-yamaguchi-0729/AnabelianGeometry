/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.Algebra.Hom
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.LinearIndependent.Basic
public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
public import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.RingTheory.TensorProduct.Basic
import StacksFrontier.LinearAlgebra.TensorProduct.SubmoduleBaseChange

/-!
# Coefficients in a disjoint span after extending scalars

The finite-family form of linear disjointness forces a linear combination to have zero
coefficients when it lies in the extended span of a disjoint base-field submodule. This is the
shared linear-algebra argument used by both place-restriction degree computations. The field
embeddings, coefficients and submodule are the supplied ones.
-/

@[expose] public section

noncomputable section

open scoped TensorProduct

namespace LinearIndependent

variable {k K F₀ F : Type*} [Field k] [Field K] [Field F₀] [Field F]
  [Algebra k F₀] [Algebra K F] [Algebra F₀ F] [Algebra k K] [Algebra k F]
  [IsScalarTower k K F] [IsScalarTower k F₀ F]

/-- Under the finite-family linear-disjointness condition, a combination of an independent
family cannot belong to the extended span of a disjoint submodule unless its coefficients vanish.
All maps are the original algebra maps into the given common field. -/
theorem coeff_eq_zero_of_disjoint_span_image
    {m : ℕ} {f₀ : Fin m → F₀} (hlin : LinearIndependent k f₀)
    (hLD : ∀ (n : ℕ) (f : Fin n → F₀) (c : Fin n → K), LinearIndependent k f →
      ∑ i, algebraMap K F (c i) * algebraMap F₀ F (f i) = 0 → ∀ i, c i = 0)
    {N : Submodule k F₀} (hdis : Disjoint (Submodule.span k (Set.range f₀)) N)
    (a : Fin m → K) {y : F}
    (hy : y ∈ Submodule.span K (algebraMap F₀ F '' (N : Set F₀)))
    (h : ∑ i, a i • algebraMap F₀ F (f₀ i) = y) : ∀ i, a i = 0 := by
  classical
  let b := Module.Free.chooseBasis k F₀
  let g := IsScalarTower.toAlgHom k F₀ F
  let e : K ⊗[k] F₀ →ₐ[K] F := AlgHom.liftEquiv k K F₀ F g
  have heb : LinearIndependent K (e.toLinearMap ∘ b.baseChange K) := by
    rw [linearIndependent_iff_linearIndepOn_finset]
    intro s
    change LinearIndependent K (fun x : s => (e.toLinearMap ∘ b.baseChange K) x)
    let i := (Fintype.equivFin s).symm
    apply (linearIndependent_equiv i).mp
    rw [Fintype.linearIndependent_iff]
    intro c hc
    apply hLD _ (b ∘ Subtype.val ∘ i) c
      (b.linearIndependent.comp _ (Subtype.val_injective.comp i.injective))
    simpa only [Function.comp_apply, Module.Basis.baseChange_apply, AlgHom.toLinearMap_apply, e,
      AlgHom.liftEquiv_tmul, Algebra.smul_def, map_one, one_mul, g,
        IsScalarTower.coe_toAlgHom'] using hc
  have einj : Function.Injective e.toLinearMap :=
    LinearMap.injective_of_linearIndependent (b.baseChange K).span_eq heb
  let P := Submodule.span k (Set.range f₀)
  have hdisK : Disjoint (P.baseChange K) (N.baseChange K) := by
    rw [disjoint_iff, ← ArtinReesBaseChange.baseChange_inf, disjoint_iff.mp hdis,
      Submodule.baseChange_bot]
  let z : K ⊗[k] F₀ := ∑ i, a i • (1 ⊗ₜ[k] f₀ i)
  have hzP : z ∈ P.baseChange K := Submodule.sum_mem _ fun i _ =>
    Submodule.smul_mem _ _ (Submodule.tmul_mem_baseChange_of_mem 1 (Submodule.subset_span ⟨i, rfl⟩))
  have hz : e.toLinearMap z = y := by
    simpa only [z, map_sum, map_smul, AlgHom.toLinearMap_apply, e, AlgHom.liftEquiv_tmul, one_smul,
      g, IsScalarTower.coe_toAlgHom'] using h
  have hyN : y ∈ (N.baseChange K).map e.toLinearMap := by
    refine Submodule.span_le.mpr ?_ hy
    rintro _ ⟨n, hn, rfl⟩
    refine ⟨1 ⊗ₜ[k] n, Submodule.tmul_mem_baseChange_of_mem 1 hn, ?_⟩
    simp only [AlgHom.toLinearMap_apply, e, AlgHom.liftEquiv_tmul, one_smul, g,
      IsScalarTower.coe_toAlgHom']
  obtain ⟨w, hw, hew⟩ := hyN
  have hzN : z ∈ N.baseChange K := (einj (hew.trans hz.symm)) ▸ hw
  have hy0 : y = 0 := hz.symm.trans (by rw [Submodule.disjoint_def.mp hdisK z hzP hzN, map_zero])
  exact hLD m f₀ a hlin (by simpa only [Algebra.smul_def] using h.trans hy0)

end LinearIndependent

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Cohomology.Sheaves.Complexes.OModulePresheafTensor
public import Nyll.SchemeTheory.Cohomology.Sheaves.BasicOpenLocalization
public import Mathlib.RingTheory.TensorProduct.Finite

/-! # Localization of tensor products of quasicoherent presheaves -/

public section

open CategoryTheory TensorProduct
universe u

namespace AlgebraicGeometry.OModulePresheaf

/-- Clearing denominators for an additive map specified on pure tensors.
Compare in the tensor product over the source ring, where localization
of both factors is already available. -/
private theorem tensor_denominators {A B M N P Q : Type u}
    [CommRing A] [CommRing B] [Algebra A B] (f : A) [IsLocalization.Away f B]
    [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]
    [AddCommGroup P] [Module A P] [Module B P] [IsScalarTower A B P]
    [AddCommGroup Q] [Module A Q] [Module B Q] [IsScalarTower A B Q]
    (a : M →ₗ[A] P) (b : N →ₗ[A] Q)
    [IsLocalizedModule (.powers f) a] [IsLocalizedModule (.powers f) b]
    (r : M ⊗[A] N →+ P ⊗[B] Q) (pure : ∀ x y, r (x ⊗ₜ y) = a x ⊗ₜ[B] b y) :
    (∀ z, ∃ n : ℕ, ∃ t, r t = algebraMap A B (f ^ n) • z) ∧
      ∀ t, r t = 0 → ∃ n : ℕ, (f ^ n) • t = 0 := by
  let e := IsLocalization.moduleTensorEquiv (.powers f) B P Q
  let m := TensorProduct.map a b
  have loc : IsLocalizedModule (.powers f) m := by
    unfold m
    infer_instance
  have compare (t : M ⊗[A] N) : e (r t) = m t := by
    induction t using TensorProduct.inductionOn with
    | tmul x y => rw [pure, show m = TensorProduct.map a b from rfl, TensorProduct.map_tmul]; rfl
    | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
  constructor
  · intro z
    obtain ⟨⟨t, ⟨_, n, rfl⟩⟩, eq⟩ := loc.surj (e z)
    refine ⟨n, t, e.injective ?_⟩
    rw [compare, map_smul, IsScalarTower.algebraMap_smul]
    exact eq.symm
  · intro t zero
    have eq : m t = m 0 := by rw [← compare, zero, map_zero, map_zero]
    obtain ⟨⟨_, n, rfl⟩, kill⟩ := loc.exists_of_eq eq
    exact ⟨n, kill.trans (smul_zero _)⟩

theorem isQuasicoherent_isCoherent_supportedIn_tensor
    {R : Type u} [CommRing R] {V : Scheme.{u}} {π : V ⟶ Spec (.of R)} (F G : OModulePresheaf π) :
    (F.IsQuasicoherent → G.IsQuasicoherent → (F.tensor G).IsQuasicoherent) ∧
    (F.IsCoherent → G.IsCoherent → (F.tensor G).IsCoherent) ∧
    (∀ Y : TopologicalSpace.Closeds V, F.SupportedIn Y ∨ G.SupportedIn Y → (F.tensor G).SupportedIn
      Y) := by
  refine ⟨?_, ?_, ?_⟩
  · intro left right U f
    let : Algebra Γ(V, U.val) Γ(V, V.basicOpen f) :=
      (V.presheaf.map (homOfLE (V.basicOpen_le f)).op).hom.toAlgebra
    have : IsLocalization.Away f Γ(V, V.basicOpen f) := U.property.isLocalization_basicOpen f
    let := chartModule U f F
    let := chartModule U f G
    have : IsScalarTower Γ(V, U.val) Γ(V, V.basicOpen f) (F.obj (V.basicOpen f)) :=
      IsScalarTower.of_algebraMap_smul fun _ _ => rfl
    have : IsScalarTower Γ(V, U.val) Γ(V, V.basicOpen f) (G.obj (V.basicOpen f)) :=
      IsScalarTower.of_algebraMap_smul fun _ _ => rfl
    have := left.localized U f
    have := right.localized U f
    exact tensor_denominators (B := Γ(V, V.basicOpen f)) f (chartRes U f F) (chartRes U f G)
      ((F.tensor G).res (V.basicOpen_le f)).toAddMonoidHom (F.tensor_res_tmul G (V.basicOpen_le f))
  · intro left right U
    have := left U
    have := right U
    change Module.Finite Γ(V, U.val) (F.obj U.val ⊗[Γ(V, U.val)] G.obj U.val)
    infer_instance
  · intro Y bound U disjoint
    change Subsingleton (F.obj U.val ⊗[Γ(V, U.val)] G.obj U.val)
    rcases bound with left | right
    · have := left U disjoint
      infer_instance
    · have := right U disjoint
      infer_instance

end AlgebraicGeometry.OModulePresheaf

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Cohomology.Sheaves.Complexes.OModulePresheafTensor
public import Nyll.SchemeTheory.Cohomology.Sheaves.OModulePresheafHom
public import Mathlib.RingTheory.Flat.Basic

/-! # Tensor products of affine maps and short exact sequences -/

@[expose] public noncomputable section

universe u

open CategoryTheory TensorProduct
open AlgebraicGeometry.Scheme.Modules (toOModulePresheaf)

namespace AlgebraicGeometry.OModulePresheaf

variable {R : Type u} [CommRing R] {V : Scheme.{u}} {π : V ⟶ Spec (.of R)}

namespace AffHom

variable {F F' G G' : OModulePresheaf π}

/-- Tensor any two maps of sections on the affine basis. -/
def tensorMap (φ : AffHom F F') (ψ : AffHom G G') :
    AffHom (F.tensor G) (F'.tensor G') where
  app U :=
    let := Scheme.TwoAffineOpenCover.algebraOfHom π U.val
    let m : (F.tensor G).obj U.val →ₗ[Γ(V, U.val)] (F'.tensor G').obj U.val :=
      TensorProduct.map (φ.appSections U) (ψ.appSections U)
    m.restrictScalars R
  app_smul U := (TensorProduct.map (φ.appSections U) (ψ.appSections U)).map_smul
  naturality {U T} h := by
    refine tensorChart_ext F G T.val _ _ fun x y => ?_
    change φ.app U (F.res h x) ⊗ₜ[Γ(V, U.val)] ψ.app U (G.res h y) =
      F'.res h (φ.app T x) ⊗ₜ G'.res h (ψ.app T y)
    rw [φ.naturality_apply (U := U) (U' := T), ψ.naturality_apply (U := U) (U' := T)]

theorem tensorMap_bijective (φ : AffHom F F') (ψ : AffHom G G') (U : V.affineOpens)
    (a : Function.Bijective (φ.app U)) (b : Function.Bijective (ψ.app U)) :
    Function.Bijective ((φ.tensorMap ψ).app U) :=
  TensorProduct.map_bijective (f := φ.appSections U) (g := ψ.appSections U) a b

end AffHom

theorem exists_affSES_tensor_of_flat
    {R : Type u} [CommRing R] {V : Scheme.{u}} {π : V ⟶ Spec (.of R)}
    {F₁ F₂ F₃ : OModulePresheaf π} (S : OModulePresheaf.AffSES F₁ F₂ F₃) (G : OModulePresheaf π)
    (hG : ∀ U : V.affineOpens, Module.Flat Γ(V, U.val) (G.obj U.val)) :
    ∃ S' : OModulePresheaf.AffSES (F₁.tensor G) (F₂.tensor G) (F₃.tensor G),
      ∀ U : V.affineOpens,
        (∀ (x : F₁.obj U.val) (y : G.obj U.val),
          S'.inc.app U (show (F₁.tensor G).obj U.val from x ⊗ₜ[Γ(V, U.val)] y) =
            (show (F₂.tensor G).obj U.val from S.inc.app U x ⊗ₜ[Γ(V, U.val)] y)) ∧
        (∀ (x : F₂.obj U.val) (y : G.obj U.val),
          S'.proj.app U (show (F₂.tensor G).obj U.val from x ⊗ₜ[Γ(V, U.val)] y) =
            (show (F₃.tensor G).obj U.val from S.proj.app U x ⊗ₜ[Γ(V, U.val)] y)) :=
  by
    let i := S.inc.tensorMap (AffHom.id G)
    let p := S.proj.tensorMap (AffHom.id G)
    have inj (U : V.affineOpens) : Function.Injective (i.app U) := by
      have := hG U
      exact Module.Flat.rTensor_preserves_injective_linearMap (S.inc.appSections U) (S.injective U)
    have surj (U : V.affineOpens) : Function.Surjective (p.app U) :=
      LinearMap.rTensor_surjective (G.obj U.val)
        (show Function.Surjective (S.proj.appSections U) from S.surjective U)
    have ex (U : V.affineOpens) : Function.Exact (i.app U) (p.app U) := by
      have := hG U
      have orig : Function.Exact (S.inc.appSections U) (S.proj.appSections U) :=
        show Function.Exact (S.inc.app U) (S.proj.app U) from LinearMap.exact_iff.mpr
          (S.exact U).symm
      exact Module.Flat.rTensor_exact (G.obj U.val) orig
    exact ⟨{ inc := i, proj := p, injective := inj, surjective := surj,
             exact := fun U => (LinearMap.exact_iff.mp (ex U)).symm },
      fun _ => ⟨fun _ _ => rfl, fun _ _ => rfl⟩⟩

end AlgebraicGeometry.OModulePresheaf

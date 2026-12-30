/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.Modules.Sections.IhomSections
public import Nyll.SchemeTheory.Modules.Tensor.Monoidal
public import Nyll.SchemeTheory.Modules.Tensor.TensorPowers
public import Nyll.SchemeTheory.Modules.Tensor.TensorSections

/-! # Functoriality of tensor sections

Specialize the sheaf-level formulas for pure tensors to the site of opens.
The bilinear map on sections also controls the effect of rescaling a factor.
-/

@[expose] public section

universe u

open CategoryTheory MonoidalCategory Opposite

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}}

theorem tensorHom_app_tensorSections {L L' M M' : X.Modules} (φ : L ⟶ L') (ψ : M ⟶ M')
    {U : X.Opens} (s : Γ(L, U)) (t : Γ(M, U)) :
    (φ ⊗ₘ ψ).app U (tensorSections s t) = tensorSections (φ.app U s) (ψ.app U t) :=
  SheafOfModules.tensorHom_val_app_tmulSection X.sheaf.obj X.ringCatSheaf.property
    φ ψ (op U) s t

theorem whiskerLeft_app_tensorSections (L : X.Modules) {M M' : X.Modules} (ψ : M ⟶ M')
    {U : X.Opens} (s : Γ(L, U)) (t : Γ(M, U)) :
    (L ◁ ψ).app U (tensorSections s t) = tensorSections s (ψ.app U t) :=
  SheafOfModules.whiskerLeft_val_app_tmulSection X.sheaf.obj X.ringCatSheaf.property
    (M := L) ψ (op U) s t

theorem whiskerRight_app_tensorSections {L L' : X.Modules} (φ : L ⟶ L') (M : X.Modules)
    {U : X.Opens} (s : Γ(L, U)) (t : Γ(M, U)) :
    (φ ▷ M).app U (tensorSections s t) = tensorSections (φ.app U s) t :=
  SheafOfModules.whiskerRight_val_app_tmulSection X.sheaf.obj X.ringCatSheaf.property
    (P := M) φ (op U) s t

theorem leftUnitor_hom_app_tensorSections {N : X.Modules} {U : X.Opens}
    (g : Γ(X, U)) (n : Γ(N, U)) :
    (λ_ N).hom.app U (tensorSections (L := 𝟙_ X.Modules) (M := N) g n) = g • n :=
  SheafOfModules.leftUnitor_hom_val_app_tmulSection X.sheaf.obj X.ringCatSheaf.property
    (P := N) (op U) g n

/-- Two scalar changes combine by multiplication on the tensor product. -/
theorem tensorSections_smul_pair {L M : X.Modules} {U : X.Opens}
    (a b : Γ(X, U)) (s : Γ(L, U)) (t : Γ(M, U)) :
    tensorSections (a • s) (b • t) = (a * b) • tensorSections s t := by
  change tensorSectionsBilin L M U (a • s) (b • t) = _
  erw [LinearMap.map_smul (tensorSectionsBilin L M U) a s, LinearMap.smul_apply,
    LinearMap.map_smul,
    smul_smul, tensorSectionsBilin_apply]

theorem tensorPowSection_smul {L : X.Modules} {U : X.Opens}
    (g : Γ(X, U)) (s : Γ(L, U)) (n : ℕ) :
    tensorPowSection (g • s) n = g ^ n • tensorPowSection s n := by
  induction n with
  | zero => erw [tensorPowSection_zero, pow_zero, one_smul]
  | succ n ih =>
    rw [tensorPowSection_succ, tensorPowSection_succ, ih, tensorSections_smul_pair, pow_succ]
    rfl

end AlgebraicGeometry.Scheme.Modules

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.Cohomology.Sheaves.OModulePresheafHom
public import Mathlib.Algebra.Module.LocalizedModule.Away
public import Mathlib.Algebra.Module.LocalizedModule.IsLocalization
public import Mathlib.Algebra.Module.LocalizedModule.Submodule

/-! # Recognizing quasicoherent subpresheaves by their images on affine charts -/

@[expose] public noncomputable section

open CategoryTheory Opposite

namespace AlgebraicGeometry.OModulePresheaf

universe u

variable {R : Type u} [CommRing R] {V : Scheme.{u}} {π : V ⟶ Spec (.of R)}
  {F G : OModulePresheaf π} (U : V.affineOpens) (f : Γ(V, U.val))

section Restriction

variable (F : OModulePresheaf π) {T W : V.Opens}

/-- Pull the scalar action back through the algebra of the smaller open. -/
abbrev moduleRestrict (h : T ≤ W) : Module Γ(V, W) (F.obj T) :=
  let := (V.presheaf.map (homOfLE h).op).hom.toAlgebra
  Module.compHom _ (algebraMap Γ(V, W) Γ(V, T))

/-- Reuse the additive map of restriction with its source-open scalar action. -/
def resₗ (h : T ≤ W) :
    let := F.moduleRestrict h
    F.obj W →ₗ[Γ(V, W)] F.obj T :=
  let := F.moduleRestrict h
  { toAddHom := (F.res h).toAddHom
    map_smul' := F.res_smul h }

end Restriction

/-- The module on a basic open, with scalars restricted from the chart. -/
@[instance_reducible] def chartModule (F : OModulePresheaf π) :
    Module Γ(V, U.val) (F.obj (V.basicOpen f)) :=
  F.moduleRestrict (V.basicOpen_le f)

/-- Restriction to the basic open as a linear map over the chart. -/
def chartRes (F : OModulePresheaf π) :
    let := chartModule U f F
    F.obj U.val →ₗ[Γ(V, U.val)] F.obj (V.basicOpen f) :=
  F.resₗ (V.basicOpen_le f)

theorem IsQuasicoherent.localized (h : F.IsQuasicoherent) :
    let := chartModule U f F
    IsLocalizedModule (Submonoid.powers f) (chartRes U f F) := by
  let := chartModule U f F
  let : Algebra Γ(V, U.val) Γ(V, V.basicOpen f) :=
    (V.presheaf.map (homOfLE (V.basicOpen_le f)).op).hom.toAlgebra
  have : IsLocalization (Submonoid.powers f) Γ(V, V.basicOpen f) :=
    U.property.isLocalization_basicOpen f
  have : IsScalarTower Γ(V, U.val) Γ(V, V.basicOpen f) (F.obj (V.basicOpen f)) :=
    IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  refine IsLocalizedModule.Away.mk_of_addCommGroup ?_ ?_ (h U f).2
  · rw [← (Algebra.lsmul Γ(V, U.val) (A := Γ(V, V.basicOpen f)) Γ(V, U.val)
      (F.obj (V.basicOpen f))).commutes]
    exact (IsLocalization.map_units Γ(V, V.basicOpen f)
      (⟨f, 1, pow_one f⟩ : Submonoid.powers f)).map _
  · intro x
    obtain ⟨m, y, eq⟩ := (h U f).1 x
    exact ⟨m, y, eq.symm⟩

theorem Hom.chartMap (φ : Hom F G) (hF : F.IsQuasicoherent) (hG : G.IsQuasicoherent) :
    let := chartModule U f F
    let := chartModule U f G
    let := hF.localized U f
    let := hG.localized U f
    ∀ x, IsLocalizedModule.map (.powers f) (chartRes U f F) (chartRes U f G)
      (φ.appSections U.val) x = φ.app (V.basicOpen f) x := by
  let := chartModule U f F
  let := chartModule U f G
  have := hF.localized U f
  have := hG.localized U f
  let p : F.obj (V.basicOpen f) →ₗ[Γ(V, U.val)] G.obj (V.basicOpen f) :=
    { toFun := φ.app _
      map_add' := map_add _
      map_smul' := fun a x => φ.app_smul _
        ((V.presheaf.map (homOfLE (V.basicOpen_le f)).op).hom a) x }
  suffices eq : IsLocalizedModule.map (.powers f) (chartRes U f F) (chartRes U f G)
      (φ.appSections U.val) = p from LinearMap.congr_fun eq
  apply IsLocalizedModule.ext (.powers f) (chartRes U f F)
    (IsLocalizedModule.map_units (chartRes U f G))
  exact LinearMap.ext fun x => (IsLocalizedModule.map_apply (.powers f)
    (chartRes U f F) (chartRes U f G) (φ.appSections U.val) x).trans
      (φ.naturality_apply (V.basicOpen_le f) x).symm

/-- Sections inside a quasicoherent ambient presheaf inherit quasicoherence
when every local image belongs to the localization of the original range. -/
theorem isQuasicoherent_of_localized_range (ι : Hom F G)
    (inj : ∀ W, Function.Injective (ι.app W)) (hG : G.IsQuasicoherent)
    (inside : ∀ (U : V.affineOpens) (f : Γ(V, U.val)),
      let := chartModule U f G
      let := hG.localized U f
      ∀ x, ι.app (V.basicOpen f) x ∈ (LinearMap.range (ι.appSections U.val)).localized₀
        (.powers f) (chartRes U f G)) : F.IsQuasicoherent := by
  intro U f
  let := chartModule U f G
  have := hG.localized U f
  constructor
  · intro x
    obtain ⟨_, ⟨y, rfl⟩, ⟨_, n, rfl⟩, eq⟩ := (Submodule.mem_localized₀ (.powers f)
      (chartRes U f G) (LinearMap.range (ι.appSections U.val)) _).mp (inside U f x)
    refine ⟨n, y, inj _ ?_⟩
    rw [ι.naturality_apply, ι.app_smul]
    exact IsLocalizedModule.mk'_eq_iff.mp eq
  · intro y hy
    have zero : G.res (V.basicOpen_le f) (ι.app U.val y) = 0 := by
      rw [← ι.naturality_apply, hy, map_zero]
    obtain ⟨n, hn⟩ := (hG U f).2 _ zero
    exact ⟨n, inj _ (by rw [ι.app_smul, map_zero, hn])⟩

end AlgebraicGeometry.OModulePresheaf

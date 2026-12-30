/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.IdealSheafModule
public import Nyll.AlgebraicCurves.Geometry.Picard.Functor.Functor
public import Nyll.AlgebraicCurves.RelativeDivisors.Cartier.Cartier
public import Nyll.SchemeTheory.Modules.PresheafInternalHom
public import Nyll.SchemeTheory.Modules.Tensor.SheafificationMonoidal
public import Nyll.SchemeTheory.Modules.Tensor.Monoidal
public import Mathlib.Util.WithWeakNamespace
public import Nyll.SchemeTheory.Modules.Invertible.Invertible

public import Nyll.SchemeTheory.Modules.Frames.IsFrameOnPullbackIsoUnit
public import Mathlib.Topology.Sheaves.SheafCondition.Sites

/-! # Regular equations give frames of the ideal module -/

@[expose] public section

universe u

open CategoryTheory TopologicalSpace

namespace AlgebraicGeometry.Scheme.Modules

/-- It suffices to check the coordinates of a proposed frame on principal opens. -/
theorem trivial_of_basic_coordinates {X : Scheme.{u}} (B : X.affineOpens)
    (M : X.Modules) (s : Γ(M, B))
    (coords : ∀ (a : Γ(X, B)) (V : X.Opens) (h : V ≤ B.val), V = X.basicOpen a →
      Function.Bijective fun r : Γ(X, V) => r • M.presheaf.map (homOfLE h).op s) :
    Nonempty ((pullback B.val.ι).obj M ≅ SheafOfModules.unit B.val.toScheme.ringCatSheaf) := by
  let U := B.val
  let D (a : Γ(X, B)) := U.ι ⁻¹ᵁ X.basicOpen a
  have basis : Opens.IsBasis (Set.range D) := by
    rw [Opens.isBasis_iff_nbhd]
    intro W x hx
    have mem : U.ι x ∈ U.ι ''ᵁ W := ⟨x, hx, rfl⟩
    obtain ⟨a, sub, inside⟩ :=
      B.property.exists_basicOpen_le ⟨_, mem⟩ (FrameBridge.image_le U W mem)
    refine ⟨D a, ⟨a, rfl⟩, inside, ?_⟩
    intro y hy
    obtain ⟨z, hz, eq⟩ := sub hy
    exact U.ι.isOpenEmbedding.injective eq ▸ hz
  let A : U.toScheme.Modules := SheafOfModules.unit U.toScheme.ringCatSheaf
  let N := (FrameBridge.restrictFunctor' U).obj M
  let φ : A ⟶ N := FrameBridge.smulSectionHom M U s
  let F : TopCat.Sheaf AddCommGrpCat.{u} U.toScheme := ⟨A.presheaf, A.isSheaf⟩
  let G : TopCat.Sheaf AddCommGrpCat.{u} U.toScheme := ⟨N.presheaf, N.isSheaf⟩
  let ψ : F ⟶ G := ⟨φ.mapPresheaf⟩
  have : IsIso ψ := by
    apply TopCat.Sheaf.isIso_iff_isIso_basis basis
    intro a
    rw [ConcreteCategory.isIso_iff_bijective]
    exact coords a _ (FrameBridge.image_le U (D a)) (by
      unfold D
      rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι,
        inf_eq_right.mpr (X.basicOpen_le a)])
  have underlying : IsIso ((TopCat.Sheaf.forget AddCommGrpCat.{u} U.toScheme).map ψ) :=
    inferInstance
  have : IsIso ((toPresheaf U.toScheme).map φ) := underlying
  have : IsIso φ := isIso_of_reflects_iso φ (toPresheaf U.toScheme)
  exact ⟨(FrameBridge.restrictFunctor'IsoPullback U).symm.app M ≪≫ (asIso φ).symm⟩

end AlgebraicGeometry.Scheme.Modules

namespace AlgebraicGeometry.Scheme.IdealSheafData

variable {X : Scheme.{u}} {I : X.IdealSheafData}

private theorem coordinate (V : X.affineOpens) (m : Γ(I.module, V))
    (a : Γ(X, V)) (ha : a ∈ nonZeroDivisors Γ(X, V))
    (span : I.ideal V = Ideal.span {a}) (image : I.moduleι.app V m = a) :
    Function.Bijective fun r : Γ(X, V) => r • m := by
  obtain ⟨range, inj⟩ := I.range_moduleIota_app_and_injective V
  have value (r : Γ(X, V)) : I.moduleι.app V (r • m) = r * a := by
    rw [Modules.Hom.app_smul, image]
    rfl
  constructor
  · intro r t eq
    exact (mul_cancel_right_mem_nonZeroDivisors ha).mp
      ((value r).symm.trans ((congrArg (I.moduleι.app V) eq).trans (value t)))
  · intro y
    have mem : (show Γ(X, V) from I.moduleι.app V y) ∈ I.ideal V := by
      change _ ∈ (I.ideal V : Set Γ(X, V))
      rw [← range]
      exact ⟨y, rfl⟩
    rw [span, Ideal.mem_span_singleton'] at mem
    obtain ⟨r, hr⟩ := mem
    exact ⟨r, inj ((value r).trans hr)⟩

theorem IsInvertible.isInvertible_module (hI : I.IsInvertible) :
    Modules.IsInvertible I.module := by
  refine ⟨fun x => ?_⟩
  obtain ⟨U, f, hx, g, regular, equation⟩ := hI x
  let B := X.affineBasicOpen f
  have mem : g ∈ Set.range (I.moduleι.app B) := by
    rw [(I.range_moduleIota_app_and_injective B).1, equation]
    exact Ideal.subset_span rfl
  obtain ⟨s, hs⟩ := mem
  refine ⟨B.val, hx, Modules.trivial_of_basic_coordinates B I.module s ?_⟩
  rintro a W h rfl
  let V := X.affineBasicOpen a
  let res := X.presheaf.map (homOfLE h).op
  refine coordinate (I := I) V _ (res g) ?_ ?_ ?_
  · let := B.property.isLocalization_basicOpen a
    exact IsLocalization.nonZeroDivisors_le_comap (M := .powers a)
      (S := Γ(X, X.basicOpen a)) regular
  · rw [← I.map_ideal (U := V) (V := B) h, equation, Ideal.map_span, Set.image_singleton]
    rfl
  · exact (ConcreteCategory.congr_hom (I.moduleι.mapPresheaf.naturality (homOfLE h).op) s).trans
      (congrArg res hs)

end AlgebraicGeometry.Scheme.IdealSheafData

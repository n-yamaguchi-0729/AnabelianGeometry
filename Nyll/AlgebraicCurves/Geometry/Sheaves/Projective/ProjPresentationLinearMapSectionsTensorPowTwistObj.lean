/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.Modules.Tensor.Monoidal
public import Nyll.SchemeTheory.Modules.Tensor.TensorPowers
public import Nyll.SchemeTheory.Modules.ProjectivePresentation.ProjectivePresentation
public import Nyll.SchemeTheory.Modules.Tensor.TensorSections
public import Nyll.AlgebraicCurves.Geometry.Projective.ProjTwistDatum
public import Nyll.SchemeTheory.Modules.Tensor.TensorFrames
public import Nyll.SchemeTheory.Modules.Tensor.TensorSectionNaturality

import Nyll.SchemeTheory.Modules.Frames.FrameBridge

/-! # Tensor powers in projective chart coordinates -/

@[expose] public section

universe u

open CategoryTheory MonoidalCategory

namespace AlgebraicGeometry.Scheme.Modules

namespace ProjPresentation

open ProjSpace LocalTrivialization

attribute [local instance] MvPolynomial.gradedAlgebra

section

variable {A : Type u} [CommRing A] {N : ℕ} {X : Scheme.{u}}
  {f : X ⟶ Spec (CommRingCat.of A)} {L : X.Modules} (P : L.ProjPresentation f N) (m : ℕ)

private noncomputable def basisAt (i : Fin (N + 1)) {V : X.Opens}
    (h : V ≤ pullbackChart P.toProj i) : Γ(X, V) ≃ₗ[Γ(X, V)] Γ(L.tensorPow m, V) :=
  have frame : IsFrameOn (P.σ i) (pullbackChart P.toProj i) := fun W _ k => P.frame i W k
  (frame.tensorPowSection m).parametrization le_top h

private theorem basisAt_apply (i : Fin (N + 1)) {V : X.Opens}
    (h : V ≤ pullbackChart P.toProj i) (a : Γ(X, V)) :
    basisAt P m i h a = a • rM (L.tensorPow m) le_top (tensorPowSection (P.σ i) m) := rfl

private noncomputable def readAt (U : X.Opens) (x : Γ(L.tensorPow m, U)) (i : Fin (N + 1)) :
    Γ(X, U ⊓ pullbackChart P.toProj i) :=
  (basisAt P m i inf_le_right).symm (rM (L.tensorPow m) inf_le_left x)

private theorem readOn {U V : X.Opens} (x : Γ(L.tensorPow m, U)) (i : Fin (N + 1))
    (h : V ≤ U ⊓ pullbackChart P.toProj i) :
    basisAt P m i (h.trans inf_le_right) (AlgebraicGeometry.Scheme.Modules.GlueOfCocycle.rO h
      (readAt P m U x i)) =
      rM (L.tensorPow m) (h.trans inf_le_left) x := by
  have eq : basisAt P m i (inf_le_right : U ⊓ pullbackChart P.toProj i ≤ _)
      (readAt P m U x i) = rM (L.tensorPow m) inf_le_left x :=
    (basisAt P m i (inf_le_right : U ⊓ pullbackChart P.toProj i ≤ _)).apply_symm_apply _
  rw [basisAt_apply] at eq ⊢
  have res := congrArg (rM (L.tensorPow m) h) eq
  rw [rM_smul, rM_rM, rM_rM] at res
  exact res

private theorem transition (i j : Fin (N + 1)) {V : X.Opens}
    (h : V ≤ pullbackChart P.toProj i) :
    rM (L.tensorPow m) (le_top : V ≤ ⊤) (tensorPowSection (P.σ j) m) =
      AlgebraicGeometry.Scheme.Modules.GlueOfCocycle.rO h (frameUnit P.toProj i j) ^ m •
        rM (L.tensorPow m) le_top (tensorPowSection (P.σ i) m) := by
  have ratio : rM L (le_top : pullbackChart P.toProj i ≤ ⊤) (P.σ j) =
      frameUnit P.toProj i j • rM L le_top (P.σ i) := (P.app_ratio_smul i j).symm
  have localRatio := congrArg (rM L h) ratio
  rw [rM_smul, rM_rM, rM_rM] at localRatio
  unfold rM
  rw [map_tensorPowSection, map_tensorPowSection, ← tensorPowSection_smul]
  exact congrArg (fun s => tensorPowSection s m) localRatio

private theorem compatible (U : X.Opens) (x : Γ(L.tensorPow m, U)) :
    TwistCompat P.toProj m U (readAt P m U x) := by
  intro i j
  let V := (U ⊓ pullbackChart P.toProj i) ⊓ pullbackChart P.toProj j
  have hi : V ≤ U ⊓ pullbackChart P.toProj i := inf_le_left
  have hj : V ≤ U ⊓ pullbackChart P.toProj j := le_inf (hi.trans inf_le_left) inf_le_right
  apply (basisAt P m i (hi.trans inf_le_right)).injective
  rw [readOn P m x i hi, basisAt_apply, mul_comm, mul_smul, ← transition P m i j]
  exact (readOn P m x j hj).symm.trans (basisAt_apply P m j (hj.trans inf_le_right) _)

private noncomputable def coordinates (U : X.Opens) :
    Γ(L.tensorPow m, U) →ₗ[Γ(X, U)] twistObj f P.toProj m U where
  toFun x := ⟨readAt P m U x, compatible P m U x⟩
  map_add' x y := by
    refine twistObj.ext (funext fun i => ?_)
    change readAt P m U (x + y) i = readAt P m U x i + readAt P m U y i
    unfold readAt rM
    rw [map_add, map_add]
  map_smul' a x := by
    refine twistObj.ext (funext fun i => ?_)
    change readAt P m U (a • x) i =
      AlgebraicGeometry.Scheme.Modules.GlueOfCocycle.rO inf_le_left a * readAt P m U x i
    unfold readAt
    erw [rM_smul, LinearEquiv.map_smul]
    rfl

private theorem singleChart {U : X.Opens} (i : Fin (N + 1)) (h : U ≤ pullbackChart P.toProj i) :
    Function.Bijective (coordinates P m U) := by
  let e := (sectionsAtEqualOpens (L.tensorPow m) (inf_eq_left.mpr h).symm).trans
    (basisAt P m i inf_le_right).symm.toEquiv
  have key (x : Γ(L.tensorPow m, U)) : (coordinates P m U x).val i = e x := rfl
  constructor
  · intro x y eq
    exact e.injective ((key x).symm.trans ((congrArg (fun t => t.val i) eq).trans (key y)))
  · intro t
    let x := e.symm (t.val i)
    have one : (coordinates P m U x).val i = t.val i := (key x).trans (e.apply_symm_apply _)
    refine ⟨x, twistObj.ext (funext fun j => ?_)⟩
    apply (AlgebraicGeometry.Scheme.Modules.GlueOfCocycle.rO_bijective_of_le_le
      (inf_le_left : (U ⊓ pullbackChart P.toProj j) ⊓ pullbackChart P.toProj i ≤ _)
      (le_inf le_rfl (inf_le_left.trans h))).injective
    rw [(coordinates P m U x).compat j i, t.compat j i, one]

end

theorem exists_linearMap_sections_tensorPow_twistObj
    {A : Type u} [CommRing A] {N : ℕ} {X : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of A)} {L :
      X.Modules}
    (𝔓 : L.ProjPresentation f N) (m : ℕ) :
    ∃ e : ∀ U : X.Opens, Γ(L.tensorPow m, U) →ₗ[Γ(X, U)] ProjSpace.twistObj f 𝔓.toProj m U,
      (∀ (U : X.Opens) (x : Γ(L.tensorPow m, U)) (i : Fin (N + 1)),
          ((e U x).val i) •
              (L.tensorPow m).presheaf.map (homOfLE (le_top : U ⊓ ProjSpace.pullbackChart 𝔓.toProj
                i ≤ ⊤)).op
                (Scheme.Modules.tensorPowSection (𝔓.σ i) m) =
            (L.tensorPow m).presheaf.map (homOfLE (inf_le_left : U ⊓ ProjSpace.pullbackChart
              𝔓.toProj i ≤ U)).op x) ∧
      (∀ (U U' : X.Opens) (h : U ≤ U') (x : Γ(L.tensorPow m, U')),
          e U ((L.tensorPow m).presheaf.map (homOfLE h).op x) = ProjSpace.twistRes f 𝔓.toProj m h
            (e U' x)) ∧
      (∀ (U : X.Opens) (i : Fin (N + 1)), U ≤ ProjSpace.pullbackChart 𝔓.toProj i →
        Function.Bijective (e U)) := by
  refine ⟨coordinates 𝔓 m, ?_, ?_, fun U => singleChart 𝔓 m (U := U)⟩
  · intro U x i
    exact (basisAt 𝔓 m i (inf_le_right : U ⊓ pullbackChart 𝔓.toProj i ≤ _)).apply_symm_apply
      (rM (L.tensorPow m) inf_le_left x)
  · intro U V h x
    refine twistObj.ext (funext fun i => ?_)
    have k : U ⊓ pullbackChart 𝔓.toProj i ≤ V ⊓ pullbackChart 𝔓.toProj i := inf_le_inf h le_rfl
    change readAt 𝔓 m U (rM (L.tensorPow m) h x) i =
      AlgebraicGeometry.Scheme.Modules.GlueOfCocycle.rO k (readAt 𝔓 m V x i)
    apply (basisAt 𝔓 m i inf_le_right).injective
    unfold readAt
    rw [LinearEquiv.apply_symm_apply, rM_rM]
    exact (readOn 𝔓 m x i k).symm

end ProjPresentation

end AlgebraicGeometry.Scheme.Modules

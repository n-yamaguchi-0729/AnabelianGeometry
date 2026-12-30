/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Geometry.Schemes.Covers.OrderedAffineCoverComap
public import Nyll.SchemeTheory.Cohomology.Sheaves.ModuleSheafPresheaf
public import Nyll.SchemeTheory.Modules.Quasicoherent.TildePullback
public import Nyll.SchemeTheory.Modules.Sections.FiniteSectionsLocallyTrivial
public import StacksFrontier.AlgebraicGeometry.Modules.AlternatingCechModuleBaseChange

/-!
# Base change for the cochains of an ordered affine cover

Restriction to increasing tuples identifies Stacks alternating Čech cochains
with ordered Čech cochains. The Stacks base-change isomorphism carries over
with its differential and pure-tensor formulas.
-/

@[expose] public section

open AlgebraicGeometry.Scheme.Modules (toOModulePresheaf)

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open scoped TensorProduct

universe u

namespace AlgebraicGeometry.OModulePresheaf

open Scheme.TwoAffineOpenCover

private theorem ordered_d {R : Type u} [CommRing R] {X : Scheme.{u}} (f : X ⟶ Spec (.of R))
    (K : X.OrderedAffineCover) (M : X.Modules) (i : ℕ) :
    letI := Stacks.Cech.cochainModule f K.U M i
    ∀ c : Stacks.Cech.alternatingSubmodule f K.U M i,
      Stacks.Cech.ordLinearEquiv f K.U M (i + 1) (Stacks.Cech.alternatingCechModuleD f K.U M i c) =
        (toOModulePresheaf f M).d K i (Stacks.Cech.ordLinearEquiv f K.U M i c) := by
  intro c
  funext s
  exact (OModulePresheaf.d_apply (toOModulePresheaf f M) K i
    (Stacks.Cech.ordLinearEquiv f K.U M i c) s).symm

theorem exists_cochain_baseChange_equiv_of_locallyTrivial
    {R : Type u} [CommRing R] {X : Scheme.{u}} (π : X ⟶ Spec (.of R)) [IsSeparated π]
    (𝒰 : X.OrderedAffineCover) (M : X.Modules)
    (htriv : ∀ x : X, ∃ (V : X.Opens), x ∈ V ∧
      Nonempty ((Scheme.Modules.pullback V.ι).obj M ≅ SheafOfModules.unit V.toScheme.ringCatSheaf))
    (A : Type u) [CommRing A] [Algebra R A] :
    ∃ E : ∀ i : ℕ, A ⊗[R] (toOModulePresheaf π M).cochain 𝒰 i ≃ₗ[A]
        (toOModulePresheaf (Limits.pullback.snd π (Scheme.TwoAffineOpenCover.specMap R A))
          ((Scheme.Modules.pullback
            (Limits.pullback.fst π (Scheme.TwoAffineOpenCover.specMap R A))).obj M)).cochain
              (𝒰.baseChange π A) i,
      (∀ i : ℕ, (E (i + 1)).toLinearMap ∘ₗ ((toOModulePresheaf π M).d 𝒰 i).baseChange A
        = (toOModulePresheaf (Limits.pullback.snd π (Scheme.TwoAffineOpenCover.specMap R A))
            ((Scheme.Modules.pullback
              (Limits.pullback.fst π (Scheme.TwoAffineOpenCover.specMap R A))).obj M)).d
                (𝒰.baseChange π A) i
          ∘ₗ (E i).toLinearMap) ∧
      (∀ (i : ℕ) (a : A) (c : (toOModulePresheaf π M).cochain 𝒰 i) (s : 𝒰.Idx i),
        E i (a ⊗ₜ[R] c) s
          = a • (toOModulePresheaf
            (Limits.pullback.snd π (Scheme.TwoAffineOpenCover.specMap R A))
              ((Scheme.Modules.pullback
                (Limits.pullback.fst π (Scheme.TwoAffineOpenCover.specMap R A))).obj M)).res
              ((𝒰.baseChange_inter π A s).le)
              ((((Scheme.Modules.pullbackPushforwardAdjunction
                (Limits.pullback.fst π (Scheme.TwoAffineOpenCover.specMap R A))).unit.app M).app
                (𝒰.inter s)).hom (c s))) := by
  have hAlg : (algebraMap R A).toAlgebra = ‹Algebra R A› :=
    Algebra.algebra_ext _ _ fun _ => rfl
  generalize hφ : algebraMap R A = φ at hAlg
  cases hAlg
  let : Algebra R A := φ.toAlgebra
  let : M.IsQuasicoherent := Scheme.Modules.isQuasicoherent_of_locallyTrivial M htriv
  let p := pullback.fst π (specMap R A)
  let fA := pullback.snd π (specMap R A)
  let MA := (Scheme.Modules.pullback p).obj M
  let F := toOModulePresheaf π M
  let FA := toOModulePresheaf fA MA
  let K := 𝒰.baseChange π A
  let hU (i : K.ι) : K.U i = p ⁻¹ᵁ 𝒰.U ((Equiv.refl 𝒰.ι) i) := rfl
  have hsq : IsPullback p fA π (Spec.map (CommRingCat.ofHom φ)) :=
    IsPullback.of_hasPullback _ _
  let hbase := fun W => Stacks.Cech.baseRingHom_comp_app φ π fA p hsq W
  let b i := Stacks.Cech.alternatingCechModuleObjBaseChangeIso p 𝒰.U K.U (Equiv.refl 𝒰.ι)
    M hU φ π fA hbase hsq 𝒰.isAffineOpen i
  let r (i : ℕ) : Stacks.Cech.alternatingCechModuleObj π 𝒰.U M i ≃ₗ[R] F.cochain 𝒰 i :=
    Stacks.Cech.ordLinearEquiv π 𝒰.U M i
  let rA (i : ℕ) : Stacks.Cech.alternatingCechModuleObj fA K.U MA i ≃ₗ[A] FA.cochain K i :=
    Stacks.Cech.ordLinearEquiv fA K.U MA i
  let E (i : ℕ) : A ⊗[R] F.cochain 𝒰 i ≃ₗ[A] FA.cochain K i :=
    ((r i).symm.baseChange R A _ _).trans ((b i).toLinearEquiv.trans (rA i))
  have hE (i : ℕ) (a : A) (c : F.cochain 𝒰 i) :
      E i (a ⊗ₜ[R] c) = rA i ((b i).hom (a ⊗ₜ[R] (r i).symm c)) := by
    rfl
  have hDiff i (a : A) (c : F.cochain 𝒰 i) :
      E (i + 1) ((F.d 𝒰 i).baseChange A (a ⊗ₜ[R] c)) = FA.d K i (E i (a ⊗ₜ[R] c)) := by
    let y := (r i).symm c
    have hy : r i y = c := (r i).apply_symm_apply c
    have hdy : F.d 𝒰 i c = r (i + 1) (Stacks.Cech.alternatingCechModuleD π 𝒰.U M i y) :=
      (congrArg (F.d 𝒰 i) hy.symm).trans (ordered_d π 𝒰 M i y).symm
    have hb := ConcreteCategory.congr_hom
      (Stacks.Cech.alternatingCechModuleObjBaseChangeIso_comm p 𝒰.U K.U (Equiv.refl 𝒰.ι)
        M hU φ π fA hbase hsq 𝒰.isAffineOpen i) (a ⊗ₜ[R] y)
    change Stacks.Cech.alternatingCechModuleD fA K.U MA i ((b i).hom (a ⊗ₜ[R] y)) =
      (b (i + 1)).hom (a ⊗ₜ[R] Stacks.Cech.alternatingCechModuleD π 𝒰.U M i y) at hb
    rw [LinearMap.baseChange_tmul, hE, hE, hdy]
    calc
      _ = rA (i + 1) ((b (i + 1)).hom
          (a ⊗ₜ[R] Stacks.Cech.alternatingCechModuleD π 𝒰.U M i y)) :=
        congrArg (fun z => rA (i + 1) ((b (i + 1)).hom (a ⊗ₜ[R] z)))
          ((r (i + 1)).symm_apply_apply _)
      _ = rA (i + 1) (Stacks.Cech.alternatingCechModuleD fA K.U MA i
          ((b i).hom (a ⊗ₜ[R] y))) := congrArg (rA (i + 1)) hb.symm
      _ = _ := ordered_d fA K MA i ((b i).hom (a ⊗ₜ[R] y))
  have hOne (i : ℕ) (c : F.cochain 𝒰 i) (s : 𝒰.Idx i) :
      E i ((1 : A) ⊗ₜ[R] c) s = FA.res ((𝒰.baseChange_inter π A s).le)
        ((((Scheme.Modules.pullbackPushforwardAdjunction p).unit.app M).app (𝒰.inter s)).hom
          (c s)) := by
    let y := (r i).symm c
    rw [hE]
    change rA i ((b i).hom ((1 : A) ⊗ₜ[R] y)) s = _
    have hb := Stacks.Cech.alternatingCechModuleObjBaseChangeIso_hom_one_tmul
      p 𝒰.U K.U (Equiv.refl 𝒰.ι) M hU φ π fA hbase hsq 𝒰.isAffineOpen i y
    refine (congrArg (fun z => rA i z s) hb).trans ?_
    have hy : y.val s.val = c s := congrFun ((r i).apply_symm_apply c) s
    change FA.res ((𝒰.baseChange_inter π A s).le)
      ((((Scheme.Modules.pullbackPushforwardAdjunction p).unit.app M).app (𝒰.inter s)).hom
        (y.val s.val)) = _
    rw [hy]
  refine ⟨E, ?_, ?_⟩
  · intro i
    apply LinearMap.ext
    intro x
    induction x using TensorProduct.inductionOn with
    | tmul a c => exact hDiff i a c
    | add x y hx hy => rw [map_add, map_add, hx, hy]
  · intro i a c s
    rw [TensorProduct.tmul_eq_smul_one_tmul a c, map_smul]
    exact congrArg (a • ·) (hOne i c s)

end AlgebraicGeometry.OModulePresheaf

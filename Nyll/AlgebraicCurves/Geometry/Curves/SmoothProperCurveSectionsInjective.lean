/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Geometry.Curves.SmoothProperCurveBase
public import Mathlib.RingTheory.TensorProduct.Maps
public import Mathlib.Algebra.Algebra.Pi

/-! # Affine test points of split finite algebras -/

@[expose] public section

open CategoryTheory CategoryTheory.Limits NeronModelInfra
open scoped TensorProduct

universe u

namespace AlgebraicGeometry.SmoothProperCurve

theorem splitFactors {R A B : Type u} [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] {d : ℕ} (e : A ⊗[R] B ≃ₐ[A] (Fin d → A)) :
    ∃ u : Fin d → SchemeHomOver (specMap R A) (specMap R B),
      ∀ (T : Type u) [CommRing T] [Nontrivial T] (s : Spec (.of T) ⟶ Spec (.of A)),
        Function.Injective fun i => s ≫ (u i).val := by
  let eval (i : Fin d) := (Pi.evalAlgHom A (fun _ : Fin d => A) i).comp e.toAlgHom
  let b (i : Fin d) := (Algebra.TensorProduct.liftEquivRight R A B A).symm (eval i)
  let u (i : Fin d) : SchemeHomOver (specMap R A) (specMap R B) :=
    ⟨Spec.map (CommRingCat.ofHom (b i).toRingHom), by
      unfold specMap Scheme.TwoAffineOpenCover.specMap
      rw [← Spec.map_comp]
      exact congrArg Spec.map (CommRingCat.hom_ext (b i).comp_algebraMap)⟩
  refine ⟨u, ?_⟩
  intro T _ _ s i j eq
  let t := Spec.preimage s
  let _ : Algebra A T := t.hom.toAlgebra
  let _ : Algebra R T := (t.hom.comp (algebraMap R A)).toAlgebra
  have : IsScalarTower R A T := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have maps (k : Fin d) : s ≫ (u k).val =
      Spec.map (CommRingCat.ofHom (b k).toRingHom ≫ t) := by
    rw [Spec.map_comp, show Spec.map t = s from Spec.map_preimage s]
  have eq := (maps i).symm.trans (eq.trans (maps j))
  have full : (Algebra.ofId A T).comp (eval i) = (Algebra.ofId A T).comp (eval j) := by
    apply (Algebra.TensorProduct.liftEquivRight R A B T).symm.injective
    exact AlgHom.toRingHom_injective (congrArg CommRingCat.Hom.hom (Spec.map_injective eq))
  by_contra ne
  let indicator (k : Fin d) : A := if k = i then 1 else 0
  have h := DFunLike.congr_fun full (e.symm indicator)
  change t.hom (e (e.symm indicator) i) = t.hom (e (e.symm indicator) j) at h
  rw [e.apply_symm_apply, show indicator i = 1 from ite_eq_left rfl,
    show indicator j = 0 from ite_eq_right (Ne.symm ne), map_one, map_zero] at h
  exact one_ne_zero h

theorem graphOfPoint_fst {X S T : Scheme.{u}} {p : X ⟶ S} {t : T ⟶ S}
    (x : SchemeHomOver t p) : (graphOfPoint x).val ≫ pullback.fst p t = x.val :=
  pullback.lift_fst _ _ _

theorem exists_sections_injective_of_tensorProduct_algEquiv_pi
    (R : Type u) [CommRing R] {C : Scheme.{u}} (c : C ⟶ Spec (.of R))
    (R₀ : Type u) [CommRing R₀] [Algebra R R₀]
    (B : Type u) [CommRing B] [Algebra R₀ B]
    (ι : Spec (.of B) ⟶ pullback c (specMap R R₀)) [IsClosedImmersion ι]
    (hι : ι ≫ baseChange R c R₀ = specMap R₀ B)
    (R' : Type u) [CommRing R'] [Algebra R R'] [Algebra R₀ R'] [IsScalarTower R R₀ R']
    (d : ℕ) (φ : R' ⊗[R₀] B ≃ₐ[R'] (Fin d → R')) :
    ∃ σ : Fin d → SchemeHomOver (𝟙 _) (baseChange R c R'),
      ∀ (k : Type u) [Field k] (s : Spec (.of k) ⟶ Spec (.of R')),
        Function.Injective fun i => s ≫ (σ i).val := by
  obtain ⟨u, separate⟩ := splitFactors φ
  let v (i : Fin d) := schemeHomOverComp (u i)
    (show SchemeHomOver (specMap R₀ B) (baseChange R c R₀) from ⟨ι, hι⟩)
  have tower : specMap R₀ R' ≫ specMap R R₀ = specMap R R' := by
    unfold specMap Scheme.TwoAffineOpenCover.specMap
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, ← IsScalarTower.algebraMap_eq R R₀ R']
  let x (i : Fin d) : SchemeHomOver (specMap R R') c :=
    ⟨(v i).val ≫ pullback.fst c (specMap R R₀), by
      rw [Category.assoc, pullback.condition, ← Category.assoc]
      exact (congrArg (· ≫ specMap R R₀) (v i).property).trans tower⟩
  refine ⟨fun i => graphOfPoint (x i), ?_⟩
  intro k _ s i j eq
  apply separate k s
  apply (cancel_mono ι).mp
  rw [Category.assoc, Category.assoc]
  change s ≫ (v i).val = s ≫ (v j).val
  apply pullback.hom_ext
  · have h := congrArg (· ≫ pullback.fst c (specMap R R')) eq
    rw [Category.assoc, Category.assoc, graphOfPoint_fst, graphOfPoint_fst] at h
    rw [Category.assoc, Category.assoc]
    exact h
  · rw [Category.assoc, Category.assoc]
    exact congrArg (s ≫ ·) ((v i).property.trans (v j).property.symm)

end AlgebraicGeometry.SmoothProperCurve

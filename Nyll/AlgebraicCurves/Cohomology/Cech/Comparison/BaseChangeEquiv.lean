/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Cohomology.Sheaves.BaseChange.CochainBaseChangeEquiv
public import Nyll.SchemeTheory.HomologicalAlgebra.LinearCochainEquiv
import Nyll.SchemeTheory.RingTheory.Flat.ModuleFlatBijectiveKerBaseChangeHomHomologyBaseChangeLinearEquiv

/-! # Cohomology after changing the base of a locally trivial module

Use the Stacks comparison on cochains. For arbitrary base rings take the
quotient projection followed by the induced equivalence. Flatness then
identifies its source and the quotient with extensions of scalars.
-/

public section

open CategoryTheory TensorProduct

universe u

namespace AlgebraicGeometry.OModulePresheaf

open Scheme.Modules (toOModulePresheaf)

private theorem quotientProjection {A : Type u} [CommRing A]
    {C D : ℕ → Type u} [∀ n, AddCommGroup (C n)] [∀ n, Module A (C n)]
    [∀ n, AddCommGroup (D n)] [∀ n, Module A (D n)]
    (d : ∀ n, C n →ₗ[A] C (n + 1)) (δ : ∀ n, D n →ₗ[A] D (n + 1))
    (E : ∀ n, C n ≃ₗ[A] D n) (comm : ∀ n x, E (n + 1) (d n x) = δ n (E n x))
    (n : ℕ) :
    ∃ φ : LinearMap.ker (d (n + 1)) →ₗ[A] LinearCech.Next δ n,
      Function.Surjective φ ∧
        LinearMap.ker φ = (LinearMap.range (d n)).comap (LinearMap.ker (d (n + 1))).subtype := by
  let B := (LinearMap.range (d n)).comap (LinearMap.ker (d (n + 1))).subtype
  let e := LinearEquiv.cochainQuotientEquiv d δ E comm n
  refine ⟨e.toLinearMap ∘ₗ B.mkQ, e.surjective.comp B.mkQ_surjective, ?_⟩
  rw [LinearEquiv.ker_comp, Submodule.ker_mkQ]

private theorem transportBaseChange {R A : Type u} [CommRing R] [CommRing A] [Algebra R A]
    {C D : ℕ → Type u} [∀ n, AddCommGroup (C n)] [∀ n, Module R (C n)]
    [∀ n, AddCommGroup (D n)] [∀ n, Module A (D n)]
    (a : ∀ n, C n →ₗ[R] C (n + 1)) (sq : ∀ n, a (n + 1) ∘ₗ a n = 0)
    (δ : ∀ n, D n →ₗ[A] D (n + 1)) (E : ∀ n, (A ⊗[R] C n) ≃ₗ[A] D n)
    (comm : ∀ n x, E (n + 1) ((a n).baseChange A x) = δ n (E n x)) :
    let d := fun n => (a n).baseChange A
    (Nonempty (LinearMap.ker (δ 0) ≃ₗ[A] LinearMap.ker (d 0)) ∧
      ∀ i, ∃ φ : LinearMap.ker (d (i + 1)) →ₗ[A] LinearCech.Next δ i,
        Function.Surjective φ ∧
          LinearMap.ker φ = (LinearMap.range (d i)).comap (LinearMap.ker (d (i + 1))).subtype) ∧
    (Module.Flat R A →
      Nonempty (LinearMap.ker (δ 0) ≃ₗ[A] A ⊗[R] LinearMap.ker (a 0)) ∧
      ∀ i, Nonempty (LinearCech.Next δ i ≃ₗ[A] A ⊗[R] LinearCech.Next a i)) := by
  intro d
  let zero := (LinearEquiv.cochainKernelEquiv d δ E comm 0).symm
  let higher := LinearEquiv.cochainQuotientEquiv d δ E comm
  refine ⟨⟨⟨zero⟩, fun n => ?_⟩, fun flat => ?_⟩
  · exact quotientProjection d δ E comm n
  · have := flat
    let cycles := LinearEquiv.ofBijective (TwoChartCech.kerBaseChangeHom (a 0) A)
      (TwoChartCech.kerBaseChangeHom_bijective_of_flat (a 0) A)
    refine ⟨⟨zero.trans cycles.symm⟩, fun n => ?_⟩
    obtain ⟨bc⟩ :=
      (Module.Flat.bijective_kerBaseChangeHom_and_nonempty_homology_baseChange_linearEquiv
        A (a n) (a (n + 1)) (sq n)).2.1
    exact ⟨(higher n).symm.trans bc.symm⟩

theorem nonempty_cech_baseChange_equiv_of_locallyTrivial
    {R : Type u} [CommRing R] {X : Scheme.{u}} (π : X ⟶ Spec (.of R)) [IsSeparated π]
    (𝒰 : X.OrderedAffineCover) (M : X.Modules)
    (htriv : ∀ x : X, ∃ (V : X.Opens), x ∈ V ∧
      Nonempty ((Scheme.Modules.pullback V.ι).obj M ≅ SheafOfModules.unit V.toScheme.ringCatSheaf))
    (A : Type u) [CommRing A] [Algebra R A] :
    (Nonempty ((toOModulePresheaf (Limits.pullback.snd π
      (Scheme.TwoAffineOpenCover.specMap R A))
          ((Scheme.Modules.pullback
            (Limits.pullback.fst π (Scheme.TwoAffineOpenCover.specMap R A))).obj M)).H0
              (𝒰.baseChange π A)
        ≃ₗ[A] LinearMap.ker (((toOModulePresheaf π M).d 𝒰 0).baseChange A)) ∧
      ∀ i : ℕ, ∃ φ : LinearMap.ker (((toOModulePresheaf π M).d 𝒰 (i + 1)).baseChange A)
        →ₗ[A]
          (toOModulePresheaf (Limits.pullback.snd π (Scheme.TwoAffineOpenCover.specMap R A))
          ((Scheme.Modules.pullback
            (Limits.pullback.fst π (Scheme.TwoAffineOpenCover.specMap R A))).obj M)).HSucc
              (𝒰.baseChange π A) i,
        Function.Surjective φ ∧
          LinearMap.ker φ = (LinearMap.range (((toOModulePresheaf π M).d 𝒰 i).baseChange
            A)).comap
            (LinearMap.ker (((toOModulePresheaf π M).d 𝒰 (i + 1)).baseChange A)).subtype) ∧
    (Module.Flat R A →
      Nonempty ((toOModulePresheaf (Limits.pullback.snd π
        (Scheme.TwoAffineOpenCover.specMap R A))
          ((Scheme.Modules.pullback
            (Limits.pullback.fst π (Scheme.TwoAffineOpenCover.specMap R A))).obj M)).H0
              (𝒰.baseChange π A)
          ≃ₗ[A] A ⊗[R] (toOModulePresheaf π M).H0 𝒰) ∧
      ∀ i : ℕ, Nonempty ((toOModulePresheaf (Limits.pullback.snd π
        (Scheme.TwoAffineOpenCover.specMap R A))
          ((Scheme.Modules.pullback
            (Limits.pullback.fst π (Scheme.TwoAffineOpenCover.specMap R A))).obj M)).HSucc
              (𝒰.baseChange π A) i
          ≃ₗ[A] A ⊗[R] (toOModulePresheaf π M).HSucc 𝒰 i)) := by
  obtain ⟨E, square, _⟩ := exists_cochain_baseChange_equiv_of_locallyTrivial π 𝒰 M htriv A
  let F := toOModulePresheaf π M
  let f := Scheme.TwoAffineOpenCover.specMap R A
  let G := toOModulePresheaf (Limits.pullback.snd π f)
    ((Scheme.Modules.pullback (Limits.pullback.fst π f)).obj M)
  exact transportBaseChange (F.d 𝒰) (F.d_comp_d 𝒰) (G.d (𝒰.baseChange π A)) E
    (fun n x => LinearMap.congr_fun (square n) x)

end AlgebraicGeometry.OModulePresheaf

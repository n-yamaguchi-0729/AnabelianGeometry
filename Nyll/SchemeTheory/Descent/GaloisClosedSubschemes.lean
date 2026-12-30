/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.Affine.ClosedBaseChangeSections
public import Mathlib.AlgebraicGeometry.Cover.MorphismProperty
public import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import Mathlib.CategoryTheory.Limits.Shapes.KernelPair
public import Mathlib.Util.WithWeakNamespace
public import StacksFrontier.AlgebraicGeometry.Descent.QuasiCoherent.GaloisFieldExtension
public import StacksFrontier.FieldTheory.GaloisTensorProduct

/-!
# Morphisms invariant under the Galois action

The Galois comparison identifies the kernel pair with the sum of the graphs
of the action. Its coequalizer descends an equivariant morphism and gives
uniqueness over any target.
-/

@[expose] public section

section

open Stacks.Descent

namespace AbelianVarieties
namespace NOSProofs
namespace FiniteGaloisDescent
universe u v

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct

namespace GaloisDescent

section Twist

variable {k K : Type u} [Field k] [Field K] [Algebra k K] {X : Scheme.{u}} (fX : X ⟶ Spec
    (CommRingCat.of k))

/-- Underlying arrow of the Galois action over the original scheme. -/
noncomputable def galTwist (σ : K ≃ₐ[k] K) :
    pullback fX (specOfExtension k K) ⟶ pullback fX (specOfExtension k K) :=
  (baseChangeOverAction k K (Over.mk fX) (.op σ)).asIso.hom.left

@[scoped simp] theorem galTwist_fst (σ : K ≃ₐ[k] K) :
    galTwist fX σ ≫ pullback.fst fX (specOfExtension k K) =
      pullback.fst fX (specOfExtension k K) :=
  baseChangeAction_comp_fst k K (Over.mk fX) (.op σ)

@[scoped simp] theorem galTwist_snd (σ : K ≃ₐ[k] K) :
    galTwist fX σ ≫ pullback.snd fX (specOfExtension k K) =
      pullback.snd fX (specOfExtension k K) ≫ Spec.map (CommRingCat.ofHom ((σ : K →ₐ[k] K) : K →+*
        K)) :=
  baseChangeAction_comp_snd k K (Over.mk fX) (.op σ)

theorem pullback_map_eq_galTwist (σ : K ≃ₐ[k] K)
    (h₁ : fX ≫ 𝟙 (Spec (CommRingCat.of k)) = 𝟙 X ≫ fX)
    (h₂ : specOfExtension k K ≫ 𝟙 (Spec (CommRingCat.of k)) =
      Spec.map (CommRingCat.ofHom ((σ : K →ₐ[k] K) : K →+* K)) ≫ specOfExtension k K) :
    pullback.map fX (specOfExtension k K) fX (specOfExtension k K) (𝟙 X) (Spec.map
      (CommRingCat.ofHom ((σ : K →ₐ[k] K) : K
        →+* K))) (𝟙 _) h₁ h₂ =
      galTwist fX σ := rfl

end Twist

section KernelPair

variable {k K : Type u} [Field k] [Field K] [Algebra k K] {X : Scheme.{u}} (fX : X ⟶ Spec
    (CommRingCat.of k))

section

variable (k K : Type u) [Field k] [Field K] [Algebra k K]

variable [FiniteDimensional k K]

/-- Artin independence gives surjectivity even without normality or separability. -/
theorem tensorSelfToPi_surjective : Function.Surjective (IsGalois.tensorProductPi k K) := by
  let χ : (K ≃ₐ[k] K) → K →* K := fun σ => σ.toRingEquiv.toRingHom.toMonoidHom
  have independent : LinearIndependent K (fun σ : K ≃ₐ[k] K => fun x : K => σ x) :=
    (linearIndependent_monoidHom K K).comp χ
      (fun _ _ e => AlgEquiv.ext (DFunLike.congr_fun e :))
  apply (LinearMap.range_eq_top (f := (IsGalois.tensorProductPi k K).toLinearMap)).mp
  apply top_unique
  rw [← span_flip_eq_top_iff_linearIndependent.mpr independent, Submodule.span_le]
  rintro _ ⟨x, rfl⟩
  exact ⟨(1 : K) ⊗ₜ[k] x,
    funext fun σ => (IsGalois.tensorEvalAlgHom_tmul σ 1 x).trans (one_mul _)⟩

end

/-- An individual component of the comparison to the kernel pair. -/
noncomputable def kpInj (σ : K ≃ₐ[k] K) :
    pullback fX (specOfExtension k K) ⟶
      pullback (pullback.fst fX (specOfExtension k K)) (pullback.fst fX (specOfExtension k K)) :=
  pullback.lift (𝟙 _) (galTwist fX σ) ((Category.id_comp _).trans (galTwist_fst fX σ).symm)

@[scoped simp] theorem kpInj_fst (σ : K ≃ₐ[k] K) : kpInj fX σ ≫ pullback.fst _ _ = 𝟙 _ :=
    pullback.lift_fst _ _ _
@[scoped simp] theorem kpInj_snd (σ : K ≃ₐ[k] K) : kpInj fX σ ≫ pullback.snd _ _ = galTwist fX σ :=
    pullback.lift_snd _ _ _

/-- Transport the standard disjoint union cover through the comparison isomorphism. -/
noncomputable def specTensorCover [FiniteDimensional k K] [IsGalois k K] :
    (Spec (CommRingCat.of (K ⊗[k] K))).OpenCover :=
  let c := galoisCoverComparison (specOfExtension k K) (specGaloisOverAction k K)
  have : IsIso c := isIso_galoisCoverComparison_spec k K
  (sigmaOpenCover (fun _ : K ≃ₐ[k] K => Spec (.of K))).pushforwardIso
    (c ≫ (pullbackSpecIso k K K).hom)

theorem hom_ext_kernelPair [FiniteDimensional k K] [IsGalois k K] {W : Scheme.{u}}
    (u₁ u₂ : pullback (pullback.fst fX (specOfExtension k K))
      (pullback.fst fX (specOfExtension k K)) ⟶ W)
    (h : ∀ σ : K ≃ₐ[k] K, kpInj fX σ ≫ u₁ = kpInj fX σ ≫ u₂) : u₁ = u₂ := by
  let c := galoisCoverComparison (baseChangeProjection k K (Over.mk fX))
    (baseChangeOverAction k K (Over.mk fX))
  have : IsIso c := isIso_galoisCoverComparison_baseChange k K (Over.mk fX)
  apply (cancel_epi c).mp
  apply Sigma.hom_ext
  intro σ
  have component : Sigma.ι (fun _ : K ≃ₐ[k] K => pullback fX (specOfExtension k K)) σ ≫ c =
      kpInj fX σ := by
    dsimp only [c, galoisCoverComparison]
    rw [Sigma.ι_comp_desc]
    rfl
  erw [← Category.assoc, ← Category.assoc, component]
  exact h σ

end KernelPair

section Descent

variable {k K : Type u} [Field k] [Field K] [Algebra k K] [FiniteDimensional k K] [IsGalois k K]
  {X Y : Scheme.{u}} (fX : X ⟶ Spec (CommRingCat.of k)) (fY : Y ⟶ Spec (CommRingCat.of k))

theorem exists_eq_pullback_map
    (f : pullback fX (specOfExtension k K) ⟶ pullback fY (specOfExtension k K))
    (hf : f ≫ pullback.snd fY (specOfExtension k K) = pullback.snd fX (specOfExtension k K))
    (hgal : ∀ σ : K ≃ₐ[k] K, galTwist fX σ ≫ f = f ≫ galTwist fY σ) :
    ∃ g : X ⟶ Y, ∃ hg : g ≫ fY = fX,
      f = pullback.map fX (specOfExtension k K) fY (specOfExtension k K) g (𝟙 _) (𝟙 _)
            (by rw [Category.comp_id, hg])
            (by rw [Category.comp_id, Category.id_comp]) := by
  let p := pullback.fst fX (specOfExtension k K)
  let q := pullback.fst fY (specOfExtension k K)
  have : Surjective p := surjective_baseChangeProjection k K (Over.mk fX)
  have : Flat (specOfExtension k K) := inferInstance
  have : QuasiCompact (specOfExtension k K) := inferInstance
  have : Flat p := inferInstanceAs (Flat (pullback.fst fX (specOfExtension k K)))
  have : QuasiCompact p := inferInstanceAs (QuasiCompact (pullback.fst fX (specOfExtension k K)))
  have : EffectiveEpi p := inferInstance
  have pair : IsKernelPair p (pullback.fst p p) (pullback.snd p p) :=
    IsPullback.of_hasPullback p p
  let D := pair.toCoequalizer (regularEpiOfEffectiveEpi p)
  have agrees : pullback.fst p p ≫ f ≫ q = pullback.snd p p ≫ f ≫ q := by
    apply hom_ext_kernelPair fX
    intro σ
    have twist := congrArg (· ≫ q) (hgal σ)
    rw [Category.assoc, Category.assoc, show galTwist fY σ ≫ q = q from galTwist_fst fY σ] at twist
    rw [← Category.assoc, kpInj_fst, Category.id_comp, ← Category.assoc (kpInj fX σ), kpInj_snd]
    exact twist.symm
  let g : X ⟶ Y := D.desc (Cofork.ofπ (f ≫ q) agrees)
  have fac : p ≫ g = f ≫ q := Cofork.IsColimit.π_desc D
  have hbase : g ≫ fY = fX := by
    apply (cancel_epi p).mp
    rw [← Category.assoc, fac, Category.assoc]
    exact (congrArg (f ≫ ·) (pullback.condition (f := fY) (g := specOfExtension k K))).trans
      ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ specOfExtension k K) hf).trans pullback.condition.symm))
  refine ⟨g, hbase, pullback.hom_ext ?_ ?_⟩
  · simp only [pullback.map, pullback.lift_fst]
    exact fac.symm
  · simpa only [pullback.map, pullback.lift_snd, Category.comp_id] using hf

end Descent

theorem isSchemeTheoreticallyDominant_specMap_of_injective
    {R S : Type u} [CommRing R] [CommRing S] (φ : R →+* S) (hφ : Function.Injective φ) :
    IsSchemeTheoreticallyDominant (Spec.map (CommRingCat.ofHom φ)) := by
  constructor
  apply Scheme.IdealSheafData.ext_of_isAffine
  refine (((Spec.map (CommRingCat.ofHom φ)).ker_apply ⟨⊤, isAffineOpen_top _⟩).trans
    (Scheme.ker_Spec_map_appTop (CommRingCat.ofHom φ))).trans ?_
  rw [CommRingCat.hom_ofHom,
    (RingHom.injective_iff_ker_eq_bot φ).mp hφ, Ideal.map_bot]
  rfl

theorem eq_of_pullback_fst_comp_eq
    {k K : Type u} [Field k] [Field K] [Algebra k K]
    {X Y : Scheme.{u}} (fX : X ⟶ Spec (CommRingCat.of k)) (fY : Y ⟶ Spec (CommRingCat.of k))
        [IsSeparated fY]
    (g₁ g₂ : X ⟶ Y)
    (H : pullback.fst fX (Spec.map (CommRingCat.ofHom (algebraMap k K))) ≫ g₁ =
      pullback.fst fX (Spec.map (CommRingCat.ofHom (algebraMap k K))) ≫ g₂) : g₁ = g₂ := by
  have : Flat (specOfExtension k K) := inferInstance
  have : QuasiCompact (specOfExtension k K) := inferInstance
  have : Surjective (pullback.fst fX (specOfExtension k K)) :=
    surjective_baseChangeProjection k K (Over.mk fX)
  have : EffectiveEpi (pullback.fst fX (specOfExtension k K)) := inferInstance
  exact (cancel_epi (pullback.fst fX (specOfExtension k K))).mp H

end GaloisDescent

open GaloisDescent in
with_weak_namespace _root_.AlgebraicGeometry
theorem exists_unique_eq_pullback_map_of_forall_galois_twist_comp_eq_of_finiteDimensional
    (k K : Type u) [Field k] [Field K] [Algebra k K] [FiniteDimensional k K] [IsGalois k K]
    (X Y : Scheme.{u}) (fX : X ⟶ Spec (CommRingCat.of k)) (fY : Y ⟶ Spec (CommRingCat.of k))
    [IsSeparated fY] [LocallyOfFiniteType fY]
    (f : pullback fX (Spec.map (CommRingCat.ofHom (algebraMap k K))) ⟶ pullback fY (Spec.map
        (CommRingCat.ofHom (algebraMap k K))))
    (hf : f ≫ pullback.snd fY (Spec.map (CommRingCat.ofHom (algebraMap k K))) =
      pullback.snd fX (Spec.map (CommRingCat.ofHom (algebraMap k K))))
    (hgal : ∀ (σ : K ≃ₐ[k] K)
      (hσ : Spec.map (CommRingCat.ofHom ((σ : K →ₐ[k] K) : K →+* K)) ≫ Spec.map (CommRingCat.ofHom
          (algebraMap k K)) =
        Spec.map (CommRingCat.ofHom (algebraMap k K))),
      pullback.map fX (Spec.map (CommRingCat.ofHom (algebraMap k K))) fX (Spec.map
          (CommRingCat.ofHom (algebraMap k K)))
          (𝟙 X) (Spec.map (CommRingCat.ofHom ((σ : K →ₐ[k] K) : K →+* K))) (𝟙 _)
          (by rw [Category.comp_id, Category.id_comp]) (by rw [Category.comp_id, hσ]) ≫ f =
        f ≫ pullback.map fY (Spec.map (CommRingCat.ofHom (algebraMap k K))) fY (Spec.map
            (CommRingCat.ofHom (algebraMap k K)))
          (𝟙 Y) (Spec.map (CommRingCat.ofHom ((σ : K →ₐ[k] K) : K →+* K))) (𝟙 _)
          (by rw [Category.comp_id, Category.id_comp]) (by rw [Category.comp_id, hσ])) :
    ∃ g : X ⟶ Y, ∃ hg : g ≫ fY = fX,
      f = pullback.map fX (Spec.map (CommRingCat.ofHom (algebraMap k K))) fY (Spec.map
          (CommRingCat.ofHom (algebraMap k K)))
            g (𝟙 _) (𝟙 _)
            (by rw [Category.comp_id, hg]) (by rw [Category.comp_id,
                Category.id_comp]) ∧
      ∀ (g' : X ⟶ Y) (hg' : g' ≫ fY = fX),
        f = pullback.map fX (Spec.map (CommRingCat.ofHom (algebraMap k K))) fY (Spec.map
            (CommRingCat.ofHom (algebraMap k K)))
              g' (𝟙 _) (𝟙 _) (by rw [Category.comp_id, hg']) (by rw [Category.comp_id,
                  Category.id_comp]) →
        g' = g := by
  obtain ⟨g, hg, fac⟩ := exists_eq_pullback_map fX fY f hf
    (fun σ => hgal σ (specMapAlgAut_comp_structureMap k K σ))
  refine ⟨g, hg, fac, fun g' _ other => ?_⟩
  apply eq_of_pullback_fst_comp_eq (K := K) fX fY
  have same := congrArg (· ≫ pullback.fst fY (specOfExtension k K)) (other.symm.trans fac)
  simp only [pullback.map, pullback.lift_fst] at same
  exact same

end FiniteGaloisDescent
end NOSProofs
end AbelianVarieties
end

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleCohomology.Sites.ConstantPresentation
public import Nyll.SchemeTheory.Etale.OverField.Decomposition
public import Mathlib.RingTheory.Etale.Field
public import Mathlib.CategoryTheory.Sites.EpiMono
public import Mathlib.CategoryTheory.ConcreteCategory.EpiMono
public import Mathlib.CategoryTheory.Sites.LocallySurjective
public import Mathlib.Algebra.Category.Grp.AB
public import Mathlib.Algebra.Category.Grp.EpiMono
public import Mathlib.FieldTheory.Galois.GaloisClosure
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.FieldTheory.Normal.Closure
public import Mathlib.FieldTheory.SeparableClosure
public import Nyll.SchemeTheory.FiniteEtale.Basic

/-!
# Refinement of covering sieves over a field by finite Galois covers
-/

@[expose] public section

noncomputable section
universe u
open AlgebraicGeometry CategoryTheory Limits Opposite

namespace EtaleCohomology

/-- The actual spectrum of a finite Galois intermediate field, as an object
of the small étale site. -/
def finiteGaloisEtaleObject (K : Type u) [Field K]
    (E : FiniteGaloisIntermediateField K (AlgebraicClosure K)) :
    (Spec (.of K)).Etale := by
  have : Algebra.FormallyEtale K E := Algebra.FormallyEtale.of_isSeparable K E
  have : Algebra.Etale K E :=
    ⟨inferInstance, Algebra.FinitePresentation.of_finiteType.mp inferInstance⟩
  have h : IsFiniteEtale (Spec.map (CommRingCat.ofHom (algebraMap K E))) := by
    rw [IsFiniteEtale.SpecMap_iff]
    change (algebraMap K E).FiniteEtale
    rw [RingHom.finiteEtale_algebraMap_iff]
    exact ⟨inferInstance, inferInstance⟩
  have : Etale (Spec.map (CommRingCat.ofHom (algebraMap K E))) := h.toEtale
  exact Scheme.Etale.mk (Spec.map (CommRingCat.ofHom (algebraMap K E)))

/-- A covering sieve of any pointed étale object over a field
has an actual finite Galois refinement over the original base field. -/
theorem exists_finiteGalois_mem_covering_sieve_of_field_object
    (K : Type u) [Field K]
    (V : (Spec (.of K)).Etale) (x : V.left)
    (S : Sieve V)
    (hS : S ∈ (Spec (.of K)).smallEtaleTopology _) :
    ∃ (E : FiniteGaloisIntermediateField K (AlgebraicClosure K))
      (f : finiteGaloisEtaleObject K E ⟶ V),
      S f := by
  obtain ⟨Y, g, y, hg, _⟩ := exists_etale_neighborhood_in_sieve S hS
    x
  obtain ⟨L, a, e, hfield, hsep, he⟩ := Scheme.Etale.exists_iso_sigmaSpec K Y
  let : Field (L y) := (hfield y).toField
  let : Algebra K (L y) := (a y).hom.toAlgebra
  have : Module.Finite K (L y) := (hsep y).1
  have : Algebra.IsSeparable K (L y) := (hsep y).2
  have : Algebra.IsSeparable K
      (IntermediateField.normalClosure K (L y) (AlgebraicClosure K)) := by
    rw [normalClosure_def]
    have : ∀ b : L y →ₐ[K] AlgebraicClosure K, Algebra.IsSeparable K b.fieldRange :=
      fun b => AlgEquiv.Algebra.isSeparable (AlgEquiv.ofInjectiveField b)
    exact IntermediateField.isSeparable_iSup K (AlgebraicClosure K)
  let E : FiniteGaloisIntermediateField K (AlgebraicClosure K) :=
    { toIntermediateField := IntermediateField.normalClosure K (L y) (AlgebraicClosure K)
      finiteDimensional := inferInstance
      isGalois := ⟨⟩ }
  let b : L y →ₐ[K] E :=
    (normalClosure.algHomEquiv K (L y) (AlgebraicClosure K)).symm
      IsAlgClosed.lift
  let l : finiteGaloisEtaleObject K E ⟶ Y := MorphismProperty.Over.homMk
    (P := show MorphismProperty Scheme.{u} from @AlgebraicGeometry.Etale) (Q := ⊤)
    (Spec.map (CommRingCat.ofHom b.toRingHom) ≫
      Sigma.ι (fun z => Spec (L z)) y ≫ e.hom) (by
        change (Spec.map (CommRingCat.ofHom b.toRingHom) ≫
          Sigma.ι (fun z => Spec (L z)) y ≫ e.hom) ≫ Y.hom =
            Spec.map (CommRingCat.ofHom (algebraMap K E))
        rw [Category.assoc, Category.assoc, he, Sigma.ι_comp_desc]
        rw [← Spec.map_comp]
        congr 1
        apply CommRingCat.hom_ext
        apply RingHom.ext
        intro k
        exact b.commutes k)
  exact ⟨E, l ≫ g, S.downward_closed hg l⟩

/-- A cover of any base field can be refined
inside its algebraic closure by an actual finite Galois extension. -/
theorem exists_finiteGalois_mem_covering_sieve_of_field
    (K : Type u) [Field K]
    (S : Sieve (Scheme.Etale.mk (𝟙 (Spec (.of K)))))
    (hS : S ∈ (Spec (.of K)).smallEtaleTopology _) :
    ∃ (E : FiniteGaloisIntermediateField K (AlgebraicClosure K))
      (f : finiteGaloisEtaleObject K E ⟶ Scheme.Etale.mk (𝟙 (Spec (.of K)))),
      S f :=
  exists_finiteGalois_mem_covering_sieve_of_field_object K
    (Scheme.Etale.mk (𝟙 (Spec (.of K)))) (default : Spec (.of K)) S hS

end EtaleCohomology

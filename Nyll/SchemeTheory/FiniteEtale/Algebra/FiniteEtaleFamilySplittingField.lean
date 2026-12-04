/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.FiniteEtale.Algebra.FiniteEtaleSplittingField
public import Mathlib.FieldTheory.Galois.GaloisClosure
public import Mathlib.FieldTheory.SeparableClosure

/-! # A common finite Galois splitting field for a finite family of finite étale algebras -/

@[expose] public section

noncomputable section

open IntermediateField
open scoped TensorProduct

namespace Algebra.IsFiniteSplit

universe u

/-- All of a finite family of finite étale algebras split over one finite
Galois subfield of the chosen closure, and over every enlargement of it. -/
theorem exists_finiteGalois_splittingField_of_family
    (k Ω : Type u) [Field k] [Field Ω] [Algebra k Ω] [IsSepClosure k Ω] [IsAlgClosed Ω]
    {I : Type u} [Finite I] (A : I → Type u)
    [∀ i, CommRing (A i)] [∀ i, Algebra k (A i)]
    [∀ i, Module.Finite k (A i)] [∀ i, Algebra.Etale k (A i)] :
    ∃ D : FiniteGaloisIntermediateField k Ω,
      ∀ E : IntermediateField k Ω, D.toIntermediateField ≤ E →
        ∀ i, Algebra.IsFiniteSplit E (E ⊗[k] A i) := by
  classical
  let : Fintype I := Fintype.ofFinite I
  choose L fL aL finL _ sepL using fun i ↦ exists_finite_separable_splittingField k (A i)
  let : ∀ i, Field (L i) := fL
  let : ∀ i, Algebra k (L i) := aL
  let : ∀ i, Module.Finite k (L i) := finL
  let ϑ (i : I) : L i →ₐ[k] Ω := IsAlgClosed.lift
  let F (i : I) := (ϑ i).fieldRange
  let : ∀ i, FiniteDimensional k (F i) :=
    fun i ↦ Module.Finite.of_surjective (ϑ i).equivFieldRange.toLinearMap
      (ϑ i).equivFieldRange.surjective
  let D₀ (i : I) : FiniteGaloisIntermediateField k Ω :=
    { normalClosure k (F i) Ω with
      finiteDimensional := normalClosure.is_finiteDimensional k (F i) Ω
      isGalois := IsGalois.normalClosure k (F i) Ω }
  let D : FiniteGaloisIntermediateField k Ω := Finset.univ.sup D₀
  refine ⟨D, fun E hDE i ↦ ?_⟩
  have hD : (D₀ i).toIntermediateField ≤ D.toIntermediateField :=
    (FiniteGaloisIntermediateField.le_iff _ _).mp (Finset.le_sup (Finset.mem_univ i))
  have hF : F i ≤ E := (IntermediateField.le_normalClosure (F i)).trans (hD.trans hDE)
  let e : L i →ₐ[k] E :=
    (IntermediateField.inclusion hF).comp (ϑ i).equivFieldRange.toAlgHom
  let : Algebra (L i) E := e.toRingHom.toAlgebra
  let : IsScalarTower k (L i) E := IsScalarTower.of_algebraMap_eq fun z ↦ (e.commutes z).symm
  let : IsFiniteSplit (L i) ((L i) ⊗[k] A i) := sepL i
  exact IsFiniteSplit.of_algEquiv
    (Algebra.TensorProduct.cancelBaseChange k (L i) E E (A i))

end Algebra.IsFiniteSplit

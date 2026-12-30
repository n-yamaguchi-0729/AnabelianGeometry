/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.Fields.AbsoluteConstantFrobenius

/-! # The normalized degree on a chosen algebraic closure -/

@[expose] public section

universe u v w

open ClassFormation LocalClassFieldTheory

namespace FunctionField

variable (k : Type u) (K : Type v) (A : Type w) [Field k] [Finite k] [Field K] [Field A]
    [Algebra k K] [Algebra K A] [IsAlgClosure K A]

section

variable [Algebra k A] [IsScalarTower k K A] [IsSepClosed A]

omit [Finite k] in
/-- Full constants give surjectivity of restriction also on a chosen algebraic
closure of the ground field, without requiring this field to be perfect. -/
theorem absoluteConstantRestriction_surjective_of_isAlgClosure
    (hsc : ∀ y : K, IsSeparable k y → y ∈ (algebraMap k K).range) :
    Function.Surjective (absoluteConstantRestriction k K A) := by
  let S := separableClosure K A
  let C := separableClosure k S
  let D := separableClosure k A
  have : IsSepClosed S := IsSepClosure.sep_closed K
  have : IsScalarTower k S A := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let i := IsScalarTower.toAlgHom k S A
  let f : C →ₐ[k] D := (i.comp C.val).codRestrict D.toSubalgebra
    fun x ↦ (map_mem_separableClosure_iff i).mpr x.property
  have hf : Function.Surjective f := by
    intro x
    let y : S := ⟨x, mem_separableClosure_iff.mpr
      ((mem_separableClosure_iff.mp x.property).tower_top K)⟩
    have hy : i y ∈ D := x.property
    exact ⟨⟨y, (map_mem_separableClosure_iff i).mp hy⟩, rfl⟩
  let e := AlgEquiv.ofBijective f ⟨f.injective, hf⟩
  intro σ
  obtain ⟨g, hg⟩ := absoluteConstantRestriction_surjective k K S hsc (e.symm.autCongr σ)
  obtain ⟨γ, hγ⟩ := AlgEquiv.restrictNormalHom_surjective A g
  refine ⟨γ, AlgEquiv.ext fun x ↦ ?_⟩
  obtain ⟨y, rfl⟩ := e.surjective x
  have he : e (absoluteConstantRestriction k K S g y) = σ (e y) := by
    rw [hg]
    exact e.apply_symm_apply _
  have hres : algebraMap S A (g (y : S)) = γ (algebraMap S A (y : S)) := by
    rw [← hγ]
    exact γ.restrictNormal_commutes S _
  refine Subtype.ext (((γ.restrictScalars k).restrictNormal_commutes D (e y)).trans ?_)
  refine hres.symm.trans ?_
  exact (congrArg (algebraMap S A) ((g.restrictScalars k).restrictNormal_commutes C y)).symm.trans
    (congrArg (fun d : D ↦ (d : A)) he)

/-- Every profinite degree occurs on the algebraic closure when all separable
constants of the ground field are already in the finite base field. -/
theorem absoluteConstantDegree_surjective_of_isAlgClosure
    (hsc : ∀ y : K, IsSeparable k y → y ∈ (algebraMap k K).range) :
    Function.Surjective (absoluteConstantDegree k K A) := by
  let _ : Fintype k := Fintype.ofFinite k
  have : IsSepClosed (separableClosure k A) := IsSepClosure.sep_closed k
  have : PerfectField (separableClosure k A) := Algebra.IsAlgebraic.perfectField k
  exact (residueAbsoluteFrobeniusEquivIn k (separableClosure k A)).symm.surjective.comp
    (absoluteConstantRestriction_surjective_of_isAlgClosure k K A hsc)

end

variable [Algebra.EssFiniteType k K]

/-- The arithmetic projection normalized by the full field of constants, for
arbitrary transcendence degree and with an algebraic closure as ambient field. -/
noncomputable def fullConstantProjection : DegreeData Gal(A/K) := by
  have : IsAlgClosed A := IsAlgClosure.isAlgClosed K
  have : Finite (algebraicClosure k K) :=
    FieldTheory.finite_algebraicClosure_of_finite_base k K
  exact ⟨absoluteConstantDegree (algebraicClosure k K) K A,
    absoluteConstantDegree_surjective_of_isAlgClosure (algebraicClosure k K) K A
      (separableConstants_fullConstants k K)⟩

/-- The kernel of normalized degree cuts out the compositum with all algebraic
constants in the chosen closure. -/
theorem fullConstantProjection_inertia [Algebra k A] [IsScalarTower k K A] :
    (fullConstantProjection k K A).inertia.toSubgroup =
      (IntermediateField.adjoin K (algebraicClosure k A : Set A)).fixingSubgroup := by
  let C := algebraicClosure k K
  have : Finite C := FieldTheory.finite_algebraicClosure_of_finite_base k K
  have : IsAlgClosed A := IsAlgClosure.isAlgClosed K
  have : IsScalarTower k C A := IsScalarTower.of_algebraMap_eq fun a ↦
    IsScalarTower.algebraMap_apply k K A a
  have h : (separableClosure C A : Set A) = (algebraicClosure k A : Set A) := by
    rw [algebraicClosure.eq_restrictScalars_of_isAlgebraic k C A]
    apply Set.ext
    intro x
    change x ∈ separableClosure C A ↔ x ∈ algebraicClosure C A
    rw [mem_separableClosure_iff, mem_algebraicClosure_iff]
    exact ⟨fun hx ↦ hx.isIntegral.isAlgebraic, fun hx ↦
      PerfectField.separable_of_irreducible (minpoly.irreducible hx.isIntegral)⟩
  rw [← h]
  exact absoluteConstantDegree_ker C K A

end FunctionField

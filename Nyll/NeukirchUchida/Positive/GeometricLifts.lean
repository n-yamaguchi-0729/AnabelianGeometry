/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.Tame.ConstantAction
public import Nyll.NeukirchUchida.Positive.ConstantCardinality

/-! # Geometric lifts of embeddings over a rational subfield -/

public section

namespace Nyll.NeukirchUchida.Positive

open IntermediateField

variable (k : Type*) {R K A : Type*} [Field k] [Finite k] [Field R] [Field K] [Field A]
    [Algebra k K] [Algebra k A] [Algebra K A] [IsScalarTower k K A] [IsAlgClosure K A]
    [Algebra R K] [Algebra R A] [IsScalarTower R K A] [IsAlgClosure R A]

/-- If the base contains every algebraic constant of the function field,
each embedding over it can be lifted to an automorphism of the algebraic
closure acting trivially on the entire constant closure. -/
theorem exists_geometric_lift
    (hc : ∀ x : algebraicClosure k K, (x : K) ∈ Set.range (algebraMap R K))
    (i : K →ₐ[R] A) :
    ∃ g : Gal(A/R), (∀ x : algebraicClosure k A, g x = x) ∧
      ∀ y, g (algebraMap K A y) = i y := by
  have : IsAlgClosed A := IsAlgClosure.isAlgClosed K
  let g := AlgEquiv.ofBijective (i.liftNormal A) (AlgHom.normal_bijective R A A _)
  have hg (x : algebraicClosure k K) :
      g (algebraMap K A x) = algebraMap K A x := by
    obtain ⟨y, hy⟩ := hc x
    rw [← hy, ← IsScalarTower.algebraMap_apply, g.commutes]
  let u : Gal(A/k) := AlgEquiv.ofCommutes g.toRingEquiv fun x ↦ by
    change g (algebraMap k A x) = algebraMap k A x
    rw [IsScalarTower.algebraMap_apply k K A]
    exact hg (algebraMap k (algebraicClosure k K) x)
  let C := algebraicClosure k A
  have : IsAlgClosure k C := algebraicClosure.isAlgClosure k A
  let e := u.restrictNormal C
  have he (x : C) : (e x : A) = g x := u.restrictNormal_commutes C x
  have hm (x : C) (hx : (x : A) ∈ perfectClosure K A) : e x = x := by
    have hs : (x : A) ∈ separableClosure k A := le_separableClosure k A C x.property
    obtain ⟨y, hy⟩ := (fixed_separable_constant_iff (K := K) k hs).mp
      ((mem_perfection_iff_fixed _).mp hx)
    apply Subtype.ext
    rw [he, ← hy]
    exact hg y
  obtain ⟨d, hd⟩ := extend_constants e hm
  refine ⟨(d.symm.restrictScalars R).trans g, ?_, ?_⟩
  · intro x
    obtain ⟨y, rfl⟩ := e.surjective x
    change g (d.symm (e y)) = (e y : A)
    rw [← hd, d.symm_apply_apply, hd, he]
  · intro y
    change g (d.symm (algebraMap K A y)) = i y
    rw [d.symm.commutes]
    exact i.liftNormal_commutes A y

end Nyll.NeukirchUchida.Positive

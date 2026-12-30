/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.LinearAlgebra.TensorProduct.Pi
public import Mathlib.RingTheory.Flat.Basic

/-! # Scalar extension of a relation among finitely many coordinates -/

@[expose] public section

universe u v

open Function
open scoped TensorProduct

namespace Submodule

variable {R : Type u} [CommRing R] (S : Type v) [CommRing S] [Algebra R S]
    {ι : Type*} (N : Submodule R (ι → R))

/-- The natural coordinate map after extending scalars of a submodule of functions. -/
noncomputable def coordinatesBaseChange :
    S ⊗[R] N →ₗ[S] (ι → S) :=
  (TensorProduct.piScalarRightHom R S S ι).comp (N.subtype.baseChange S)

/-- On elementary tensors, the coordinates are the original entries
scaled by the left factor. -/
theorem coordinatesBaseChange_tmul (s : S) (x : N) (i : ι) :
    N.coordinatesBaseChange S (s ⊗ₜ[R] x) i = x.val i • s := by
  change TensorProduct.piScalarRightHom R S S ι (s ⊗ₜ[R] x.val) i = _
  rw [TensorProduct.piScalarRightHom_tmul]

variable [Module.Flat R S]

/-- Flat scalar extension retains all coordinate information in a
submodule of a finite product. -/
theorem coordinatesBaseChange_injective [Finite ι] :
    Injective (N.coordinatesBaseChange S) := by
  classical
  let := Fintype.ofFinite ι
  exact (TensorProduct.piScalarRight R S S ι).injective.comp
    (Module.Flat.lTensor_preserves_injective_linearMap (M := S) N.subtype N.injective_subtype)

/-- The equation cutting out the hyperplane of vectors with sum zero
is preserved by flat scalar extension, even for an empty index set. -/
theorem mem_range_coordinatesBaseChange_iff_sum_eq_zero [Fintype ι]
    (hN : ∀ f : ι → R, f ∈ N ↔ ∑ i, f i = 0) (g : ι → S) :
    g ∈ (N.coordinatesBaseChange S).range ↔ ∑ i, g i = 0 := by
  classical
  let L : (ι → R) →ₗ[R] R :=
    { toFun := fun f ↦ ∑ i, f i
      map_add' := fun f h ↦ Finset.sum_add_distrib
      map_smul' := fun c f ↦ (Finset.mul_sum _ _ _).symm }
  have hex : Function.Exact N.subtype L := by
    intro f
    change (∑ i, f i) = 0 ↔ ∃ x : N, x.val = f
    rw [← hN]
    exact ⟨fun h ↦ ⟨⟨f, h⟩, rfl⟩, fun ⟨x, hx⟩ ↦ hx ▸ x.property⟩
  let E := TensorProduct.piScalarRight R S S ι
  have he (z : S ⊗[R] (ι → R)) :
      TensorProduct.rid R S (L.lTensor S z) = ∑ i, E z i := by
    induction z using TensorProduct.inductionOn with
    | tmul s f =>
      change (∑ i, f i) • s = ∑ i, TensorProduct.piScalarRightHom R S S ι (s ⊗ₜ[R] f) i
      rw [TensorProduct.piScalarRightHom_tmul, Finset.sum_smul]
    | add z w hz hw =>
      rw [map_add, map_add, hz, hw, map_add]
      exact Finset.sum_add_distrib.symm
  obtain ⟨z, rfl⟩ := E.surjective g
  rw [← he, LinearEquiv.map_eq_zero_iff, Module.Flat.lTensor_exact S hex z]
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨x, E.injective hx⟩
  rintro ⟨x, rfl⟩
  exact ⟨x, rfl⟩

end Submodule

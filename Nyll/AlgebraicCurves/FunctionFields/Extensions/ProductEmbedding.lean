/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.AlgebraicCurves.FunctionFields.Extensions.MixedProducts
public import Nyll.GaloisCohomology.FieldTheory.EmbeddingOrbit

/-! # Mixed products for a pair of coefficient embeddings -/

public section

namespace AlgebraicCurve

open IntermediateField GaloisCohomology

variable {k A C X J ι : Type*} [Field k] [Field A] [Field C] [Field X]
    [Algebra k A] [Algebra k C] [IsAlgClosed A] [IsAlgClosed C] [IsAlgClosed X] [Infinite k]

/-- Express mixed product descent using two embeddings into a field
and one basis remaining independent over the second field. -/
theorem range_of_mixed_products (i : A →+* X) (j : C →+* X)
    (he : ∀ a : k, i (algebraMap k A a) = j (algebraMap k C a)) (b : Module.Basis J k A)
    (hi : let _ := j.toAlgebra
          LinearIndependent C (i ∘ b))
    (s : Finset ι) (z : ι → X) (t : Finset k) (ht : 2 * s.card < t.card)
    (h : ∀ x ∈ t, ∃ d : ℕ, d ≠ 0 ∧ ∃ (a : A) (c : C),
      (∏ r ∈ s, (z r - i (algebraMap k A x))) ^ d = i a * j c)
    {r : ι} (hr : r ∈ s) (hz : z r ∉ Set.range j) : z r ∈ Set.range i := by
  let _ : Algebra k X := (i.comp (algebraMap k A)).toAlgebra
  let _ : Algebra C X := j.toAlgebra
  have tower := IsScalarTower.of_algebraMap_eq (R := k) (S := C) (A := X) he
  let f : A →ₐ[k] X := { toRingHom := i, commutes' := fun _ ↦ rfl }
  let u := IsScalarTower.toAlgHom k C X
  have hf : IsAlgClosed f.fieldRange := closed_fieldRange f
  have hu : IsAlgClosed u.fieldRange := closed_fieldRange u
  have hd : f.fieldRange.LinearDisjoint C := by
    apply LinearDisjoint.of_basis_left (b.map (AlgEquiv.ofInjectiveField f).toLinearEquiv)
    exact hi
  refine mem_of_mixed_products f.fieldRange u.fieldRange (linearDisjoint_iff'.mpr hd)
    s z t ht (fun x hx ↦ ?_) hr hz
  obtain ⟨d, hn, a, c, h⟩ := h x hx
  exact ⟨d, hn, ⟨_, a, rfl⟩, ⟨_, c, rfl⟩, h⟩

end AlgebraicCurve

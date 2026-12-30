/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Detection.OpenGroup
public import Nyll.NeukirchUchida.Detection.Class

/-! # Restriction of classes to a finite extension inside the separable closure -/

public section

open IntermediateField

namespace Nyll.NeukirchUchida.Detection

universe u
variable {K Ω : Type u} [Field K] [Field Ω] [CharZero K] [Algebra K Ω] [IsAlgClosure K Ω]
    {p : ℕ} (U : OpenSubgroup Gal(Ω/K))

local notation "E" => fixedField U.toSubgroup

theorem open_restriction :
    ∃ (j : Ω →+* SeparableClosure E) (r : Gal(SeparableClosure E/E) →ₜ* Gal(Ω/K)),
      (∀ x : K, j (algebraMap K Ω x) =
        algebraMap E (SeparableClosure E) (algebraMap K E x)) ∧
      (∀ σ x, j (r σ x) = σ (j x)) ∧
      ∀ c : Gal(Ω/K) → Gal(Ω/K) → ZMod p,
        Boundary (fun g h ↦ c (r g) (r h)) → Boundary (fun g h : U ↦ c g h) := by
  let : Algebra E (SeparableClosure E) := (separableClosure E (AlgebraicClosure E)).algebra
  let e := openClosureEquiv U
  let i := openSeparableEquiv U
  let r : Gal(SeparableClosure E/E) →ₜ* Gal(Ω/K) :=
    ⟨U.toSubgroup.subtype.comp i.toMonoidHom, continuous_subtypeVal.comp i.continuous⟩
  refine ⟨e.symm.toRingHom, r, ?_, ?_, ?_⟩
  · intro x
    rw [IsScalarTower.algebraMap_apply K E Ω]
    exact e.symm.commutes _
  · intro σ x
    apply e.injective
    change e (e.symm ((i σ).val x)) = e (σ (e.symm x))
    rw [e.apply_symm_apply, ← openSeparableEquiv_apply U, e.apply_symm_apply]
  intro c h
  have ht : Boundary (fun g h : U ↦ c (i (i.symm g)) (i (i.symm h))) :=
    h.pull i.symm.toMonoidHom i.symm.continuous
  simpa only [i.apply_symm_apply] using ht

end Nyll.NeukirchUchida.Detection

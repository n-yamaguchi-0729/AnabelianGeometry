/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.Algebra.Brauer.Kummer
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-! # Constant coordinates for Kummer coefficients -/

@[expose] public section

open ClassFieldTheory.Brauer

namespace Nyll.NeukirchUchida.Detection

universe u
variable {K L : Type u} [Field K] [Field L] {p : ℕ} {ζ : Kˣ}

/-- A primitive root of unity remains primitive under a field embedding. -/
theorem primitive_map (hζ : IsPrimitiveRoot ζ p) (f : K →+* L) :
    IsPrimitiveRoot (Units.map f.toMonoidHom ζ) p :=
  hζ.map_of_injective (Units.map_injective (f := f.toMonoidHom) f.injective)

variable [NeZero p]

/-- Identify powers in the unit group with the coefficient submodule. -/
noncomputable def asTorsion {w : (SeparableClosure K)ˣ}
    (h : IsPrimitiveRoot w p) :
    Additive (Subgroup.zpowers w) ≃+ separableMuTopRep K p where
  toFun x := ⟨Additive.ofMul (x.toMul : (SeparableClosure K)ˣ), by
    exact h.zpowers_eq.le x.toMul.property⟩
  invFun x := Additive.ofMul ⟨(show Additive (SeparableClosure K)ˣ from x.val).toMul, by
    rw [h.zpowers_eq]
    exact x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

/-- Use powers of the chosen primitive root as coordinates. -/
noncomputable def muEquiv (hζ : IsPrimitiveRoot ζ p) : ZMod p ≃+ separableMuTopRep K p :=
  let h := primitive_map hζ (algebraMap K (SeparableClosure K))
  h.zmodEquivZPowers.trans (asTorsion h)

theorem muEquiv_apply (hζ : IsPrimitiveRoot ζ p) (a : ZMod p) :
    separableMuInclusion K p (muEquiv hζ a) =
      baseUnitValue K (ζ ^ a.val) := by
  unfold muEquiv
  rw [AddEquiv.trans_apply]
  let h := primitive_map hζ (algebraMap K (SeparableClosure K))
  have he := h.zmodEquivZPowers_apply_natCast a.val
  rw [ZMod.natCast_zmod_val] at he
  rw [he]
  change _ = Additive.ofMul (Units.map (algebraMap K (SeparableClosure K)).toMonoidHom (ζ ^ a.val))
  rw [map_pow]
  rfl

theorem mu_trivial (hζ : IsPrimitiveRoot ζ p) (σ : Gal(SeparableClosure K/K))
    (x : separableMuTopRep K p) : (separableMuTopRep K p).ρ σ x = x := by
  obtain ⟨a, rfl⟩ := (muEquiv hζ).surjective x
  apply Subtype.ext
  change (unitsRep K).ρ σ (separableMuInclusion K p (muEquiv hζ a)) =
    separableMuInclusion K p (muEquiv hζ a)
  rw [muEquiv_apply, baseUnitValue_invariant]

end Nyll.NeukirchUchida.Detection

/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.KummerMap.Hilbert90
public import Nyll.NeukirchUchida.Positive.RootCharacter
public import Nyll.GaloisCohomology.Kummer.Concrete.ContinuousCharacters

/-! # An eigenvector for any continuous character with fixed coefficients -/

public section

namespace Nyll.NeukirchUchida.Positive

open KummerTheory Nyll.NeukirchUchida.Cyclotomic

variable {K S : Type*} [Field K] [Field S] [Algebra K S] [IsGalois K S]
    {n : ℕ} {ζ : Sˣ}

/-- Realize a character by the action on a single nonzero vector in the
ambient field, without requiring a finite ambient extension. -/
theorem eigenvector (hζ : IsPrimitiveRoot ζ n) (hf : ∀ g : Gal(S/K), Fixes g n)
    (c : Gal(S/K) → ZMod n) (hc : Continuous c) (ha : ∀ g h, c (g * h) = c g + c h) :
    ∃ y : S, y ≠ 0 ∧ ∀ g : Gal(S/K), g y = (primitiveRootCoordinate hζ (c g) : S) * y := by
  let χ : Gal(S/K) →ₜ* Multiplicative (ZMod n) :=
    { toFun g := Multiplicative.ofAdd (c g)
      map_one' := by
        have h := ha 1 1
        rw [one_mul] at h
        exact congrArg Multiplicative.ofAdd (add_left_cancel (h.symm.trans (add_zero _).symm))
      map_mul' := fun g h ↦ congrArg Multiplicative.ofAdd (ha g h)
      continuous_toFun := continuous_of_discreteTopology.comp hc }
  obtain ⟨D, ψ, he⟩ := continuousCharacter_factors_through_finiteGalois χ
  have hd (g h : Gal(S/K)) (hgh : ∀ x : D, g x = h x) : c g = c h := by
    have hh : AlgEquiv.restrictNormalHom D g = AlgEquiv.restrictNormalHom D h := by
      apply AlgEquiv.ext
      intro x
      apply (algebraMap D S).injective
      exact (AlgEquiv.restrictNormal_commutes g D x).trans
        ((hgh x).trans (AlgEquiv.restrictNormal_commutes h D x).symm)
    change (χ.toMonoidHom g).toAdd = (χ.toMonoidHom h).toAdd
    rw [← he, MonoidHom.comp_apply, MonoidHom.comp_apply, hh]
  let H := (⊤ : OpenSubgroup Gal(S/K))
  let f (g : H) : S := primitiveRootCoordinate hζ (c g.val)
  have hmul (g h : H) : f (g * h) = f g * g.val (f h) := by
    have hpow : f h ^ n = 1 := by
      unfold f
      rw [← Units.val_pow_eq_pow_val, primitiveRootCoordinate_pow_eq_one, Units.val_one]
    rw [hf g.val _ hpow]
    unfold f
    rw [show (g * h).val = g.val * h.val from rfl, ha, primitiveRootCoordinate_add,
      Units.val_mul]
  obtain ⟨y, hy, h⟩ := KummerMap.finite_hilbert90 (H := H) D.toIntermediateField f
    (fun g ↦ Units.ne_zero _) hmul
    (fun g h hh ↦ congrArg (fun a ↦ (primitiveRootCoordinate hζ a : S)) (hd g h hh))
  exact ⟨y, hy, fun g ↦ h ⟨g, Subgroup.mem_top g⟩⟩

end Nyll.NeukirchUchida.Positive

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.GrothendieckConjecture.MStep.NumberField.MixedQuotient.PuncturedCurves.TranslationLattice
public import Mathlib.Algebra.Group.Subgroup.Basic

/-!
# Descent of a finite quotient through reduction

The finite-level descent step of *Frobenius on coinvariants and cyclic towers
in metabelian geometry*. A lattice of integral functions on the quotient is
tested on point indicators after clearing their denominators.
-/

public section

namespace AnabelianGeometry.ArithmeticIsomorphisms

/-- If translations by points reducing to zero act identically on the reduced
lattice, the quotient map factors uniquely through reduction. -/
theorem existsUnique_factor_of_integral_translations
    {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    {G B T : Type*} [AddCommGroup G] [AddCommGroup B] [AddCommGroup T] [Finite T]
    (red : G →+ B) (surj : Function.Surjective red) (q : G →+ T)
    (L : Submodule ℤ_[p] (T → ℤ_[p]))
    (span : ∀ f : T → ℤ_[p], ∃ a : ℤ_[p], a ≠ 0 ∧ a • f ∈ L)
    (translations : ∀ x ∈ red.ker, ∃ S : L ≃ₗ[ℤ_[p]] L,
      (∀ (f : L) (t : T), (S f).val t = f.val (t + q x)) ∧
      ∀ f : L, ∃ g : L, S f - f = (p : ℤ_[p]) • g) :
    ∃! r : B →+ T, r.comp red = q := by
  classical
  have sep (t : T) (ht : t ≠ 0) : ∃ f : L, f.val t ≠ f.val 0 := by
    obtain ⟨a, ha, h⟩ := span (fun z => if z = 0 then 1 else 0)
    refine ⟨⟨_, h⟩, ?_⟩
    simp only [Pi.smul_apply, ht, ↓reduceIte, smul_eq_mul]
    exact (mul_right_injective₀ ha).ne zero_ne_one
  have hker : red.ker ≤ q.ker := by
    intro x hx
    obtain ⟨S, act, trivial⟩ := translations x hx
    exact translation_eq_zero_of_trivial_mod_prime hp L sep (q x) S act trivial
  refine ⟨red.liftOfSurjective surj ⟨q, hker⟩, ?_, ?_⟩
  · exact AddMonoidHom.liftOfRightInverse_comp
      red (Function.surjInv surj) (Function.rightInverse_surjInv surj) ⟨q, hker⟩
  · intro r hr
    apply AddMonoidHom.ext
    intro b
    obtain ⟨x, rfl⟩ := surj b
    exact (DFunLike.congr_fun hr x).trans
      (AddMonoidHom.liftOfRightInverse_comp_apply
        red (Function.surjInv surj) (Function.rightInverse_surjInv surj)
        ⟨q, hker⟩ x).symm

end AnabelianGeometry.ArithmeticIsomorphisms

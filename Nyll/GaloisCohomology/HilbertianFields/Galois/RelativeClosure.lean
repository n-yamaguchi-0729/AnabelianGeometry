/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.HilbertianFields.Specialization.Ultrapower
public import Mathlib.Algebra.Polynomial.Roots

/-!
# Relative algebraic closure in a field ultrapower

An algebraic germ takes values almost everywhere in the finite root set
of a single polynomial. An ultrafilter then selects one of those values.
-/

@[expose] public section

namespace HilbertianFields

open Filter Polynomial

variable {Ω I : Type*} [Field Ω] {D : Ultrafilter I}

/-- A fixed polynomial evaluates pointwise on a germ. -/
theorem polynomial_aeval_germ (D : Ultrafilter I) (f : I → Ω) (p : Polynomial Ω) :
    aeval (Germ.coeRingHom D.toFilter f) p =
      Germ.coeRingHom D.toFilter (fun i ↦ p.eval (f i)) := by
  induction p using Polynomial.induction_on with
  | C c =>
    simp only [aeval_C, eval_C]
    rfl
  | add p q hp hq =>
    simp only [map_add, eval_add, hp, hq]
    rfl
  | monomial n a ih =>
    rw [pow_succ, ← mul_assoc, map_mul, aeval_X, ih]
    simp only [eval_mul, eval_X]
    rfl

/-- A field is relatively algebraically closed in every ultrapower of itself. -/
theorem mem_bot_of_isAlgebraic_germ {x : Germ D.toFilter Ω} (hx : IsAlgebraic Ω x) :
    x ∈ (⊥ : IntermediateField Ω (Germ D.toFilter Ω)) := by
  classical
  induction x using Germ.inductionOn with
  | _ f =>
    obtain ⟨p, hp, he⟩ := hx
    have hz : ∀ᶠ i in D.toFilter, p.eval (f i) = 0 :=
      Germ.coe_eq.mp ((polynomial_aeval_germ D f p).symm.trans he)
    have hr : ∀ᶠ i in D.toFilter, ∃ a ∈ (p.roots.toFinset : Set Ω), a = f i := by
      filter_upwards [hz] with i hi
      exact ⟨f i, Multiset.mem_toFinset.mpr ((mem_roots hp).mpr hi), rfl⟩
    obtain ⟨a, _, ha⟩ := (Ultrafilter.eventually_exists_mem_iff
      p.roots.toFinset.finite_toSet).mp hr
    exact IntermediateField.mem_bot.mpr ⟨a, Germ.coe_eq.mpr ha⟩

end HilbertianFields

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/
module

public import Nyll.AnabelianGeometry.KummerTheory.CyclotomicInfiniteOrder

/-! # Infinite-order cyclotomic elements in the original chosen algebraic closure -/

@[expose] public section

namespace KummerTheory

/-- The same original algebraic closure used in the curve's arithmetic exact
sequence supplies an infinite-order cyclotomic element. -/
theorem exists_infiniteOrder_cyclotomic_in_closure_of_fg
    (K Ω : Type) [Field K] [CharZero K] [Field Ω] [Algebra K Ω]
    [IsAlgClosed Ω] [IsAlgClosure K Ω] (hfg : Field.FG K)
    (p : ℕ) [Fact p.Prime] :
    ∃ σ : Gal(Ω/K), ¬ IsOfFinOrder (cyclotomicCharacter Ω p σ.toRingEquiv) := by
  let : CharZero Ω := charZero_of_injective_algebraMap (algebraMap K Ω).injective
  let : IsGalois K Ω :=
    { to_isSeparable := inferInstance
      to_normal := inferInstance }
  have (i : ℕ) : HasEnoughRootsOfUnity Ω (p ^ i) := inferInstance
  have hRoots (E : IntermediateField K Ω)
      (hE : FiniteDimensional K E) : Finite (CommGroup.primaryComponent Eˣ p) := by
    let : FiniteDimensional K E := hE
    exact FieldTheory.finite_primaryComponent_finiteExtension_of_fg_charZero K hfg E p
  exact exists_infiniteOrder_of_infinite_padicUnit_range p
    ((cyclotomicCharacter Ω p).comp (MulSemiringAction.toRingAut Gal(Ω/K) Ω))
    (infinite_range_cyclotomicCharacter_of_finite_primary p hRoots)

end KummerTheory

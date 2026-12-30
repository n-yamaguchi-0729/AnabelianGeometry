/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/
module

public import Nyll.GaloisCohomology.Kummer.Concrete.CyclotomicInfiniteImage
public import Nyll.GaloisCohomology.FieldTheory.FinitelyGeneratedCharZero
public import Nyll.GaloisCohomology.FieldTheory.PadicFiniteTypeRoots
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-!
# An actual infinite-order cyclotomic scalar over a finitely generated field

Finite extensions of the original field have finite primary roots of unity, so the actual
cyclotomic character has infinite image. Finiteness of torsion in the p-adic field then
supplies an original Galois element with an infinite-order cyclotomic unit. The peripheral
argument needs no additional openness or choice-of-scalar assumption.
-/

@[expose] public section
noncomputable section

namespace KummerTheory

/-- An infinite set of p-adic units contains an element of infinite order. -/
theorem exists_infiniteOrder_of_infinite_padicUnit_range
    (p : ℕ) [Fact p.Prime] {G : Type*} (χ : G → (PadicInt p)ˣ)
    (hinfinite : Set.Infinite (Set.range χ)) : ∃ g : G, ¬ IsOfFinOrder (χ g) := by
  classical
  by_contra h
  have hall : ∀ g : G, IsOfFinOrder (χ g) := by
    intro g
    by_contra hg
    exact h ⟨g, hg⟩
  let f : (PadicInt p)ˣ →* (Padic p)ˣ := Units.map PadicInt.Coe.ringHom.toMonoidHom
  have hf : Function.Injective f := Units.map_injective Subtype.val_injective
  let : Finite (CommGroup.torsion (Padic p)ˣ) :=
    AbFaithfulness.finite_torsion_finiteExtension_padic p (Padic p)
  let t : Set.range χ → CommGroup.torsion (Padic p)ˣ := fun z =>
    ⟨f z.val, by
      obtain ⟨g, hg⟩ := z.property
      rw [← hg]
      exact CommGroup.le_comap_torsion f (hall g)⟩
  have ht : Function.Injective t := by
    intro x y hxy
    exact Subtype.ext (hf (congrArg Subtype.val hxy))
  let : Finite (Set.range χ) := Finite.of_injective t ht
  exact hinfinite (Set.toFinite _)

/-- The original absolute Galois group has an element with infinite-order p-adic
cyclotomic image; finite generation and characteristic zero supply every input. -/
theorem exists_infiniteOrder_cyclotomic_of_fg
    (K : Type) [Field K] [CharZero K] (hfg : Field.FG K)
    (p : ℕ) [Fact p.Prime] :
    ∃ σ : Gal(AlgebraicClosure K/K),
      ¬ IsOfFinOrder (cyclotomicCharacter (AlgebraicClosure K) p σ.toRingEquiv) := by
  have (i : ℕ) : HasEnoughRootsOfUnity (AlgebraicClosure K) (p ^ i) := inferInstance
  have hRoots (E : IntermediateField K (AlgebraicClosure K))
      (hE : FiniteDimensional K E) : Finite (CommGroup.primaryComponent Eˣ p) := by
    let : FiniteDimensional K E := hE
    exact FieldTheory.finite_primaryComponent_finiteExtension_of_fg_charZero K hfg E p
  exact exists_infiniteOrder_of_infinite_padicUnit_range p
    ((cyclotomicCharacter (AlgebraicClosure K) p).comp
      (MulSemiringAction.toRingAut Gal(AlgebraicClosure K/K) (AlgebraicClosure K)))
    (infinite_range_cyclotomicCharacter_of_finite_primary p hRoots)

end KummerTheory

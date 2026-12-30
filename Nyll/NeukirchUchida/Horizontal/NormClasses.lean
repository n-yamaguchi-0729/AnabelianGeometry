/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.KummerMap.Divisibility
public import Mathlib.RingTheory.Norm.Basic

/-!
# Norms of systems of power classes

Taking the norm commutes with passing to a smaller exponent.
-/

@[expose] public section

namespace Nyll.NeukirchUchida.Horizontal

open KummerMap

variable (R : Type*) {F : Type*} [Field R] [Field F]
    [Algebra R F]

/-- The norm homomorphism on power classes. -/
noncomputable def classNorm (n : ℕ) : Classes n F →* Classes n R :=
  let f := Units.map (Algebra.norm R (S := F))
  QuotientGroup.map _ _ f (by
    rintro _ ⟨x, rfl⟩
    exact ⟨f x, (map_pow f x n).symm⟩)

theorem classNorm_classOf (n : ℕ) (x : Fˣ) :
    classNorm R n (classOf n x) = classOf n (Units.map (Algebra.norm R) x) := rfl

/-- The coherent family obtained by pushing each class to the base. -/
noncomputable def normClasses (p : ∀ n : ℕ, n ≠ 0 → Classes n F)
    (n : ℕ) (hn : n ≠ 0) : Classes n R :=
  classNorm R n (p n hn)

theorem normClasses_coherent {p : ∀ n : ℕ, n ≠ 0 → Classes n F}
    (hp : ∀ m n hm hn (d : m ∣ n), reduce d (p n hn) = p m hm)
    (m n : ℕ) (hm : m ≠ 0) (hn : n ≠ 0) (d : m ∣ n) :
    reduce d (normClasses R p n hn) = normClasses R p m hm := by
  obtain ⟨a, ha⟩ := classOf_surjective n (p n hn)
  rw [normClasses, normClasses, ← hp _ _ hm hn d, ← ha, classNorm_classOf,
    reduce_classOf, reduce_classOf, classNorm_classOf]

end Nyll.NeukirchUchida.Horizontal

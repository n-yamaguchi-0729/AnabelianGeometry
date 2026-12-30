/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.Rank.LimitUnits
public import Nyll.NeukirchUchida.Positive.GeometricTransport

/-! # An infinite family of translates with constant ratios on the opposite side -/

public section

namespace Nyll.NeukirchUchida.Positive

open Filter IntermediateField IsLocalRing KummerMap
open scoped Horizontal
open Horizontal (limitRing)

variable {ι K L A B : Type*} [Field K] [Field L] [Field A] [Field B]
    [Algebra K A] [Algebra L B] [IsAlgClosure K A] [IsAlgClosure L B]
    {p ℓ : ℕ} [Fact p.Prime] [Fact ℓ.Prime]
    [Algebra (ZMod p) L]
    [Algebra (ZMod p) A] [Algebra (ZMod p) B]

local notation "C" => constantExtension (ZMod p) K A
local notation "D" => constantExtension (ZMod p) L B
local notation "k" => algebraicClosure (ZMod p) A

/-- Even over a finite ground field one can translate a fixed
coordinate by infinitely many distinct constants in the geometric
field, avoiding the zero translate. -/
theorem nonzero_translates (t : K) :
    ∃ (c : ℕ ↪ k) (x : ℕ → (C)ˣ), ∀ n,
      algebraMap C A (x n) = algebraMap K A t - (c n : A) := by
  have : IsAlgClosed A := IsAlgClosure.isAlgClosed K
  have : IsAlgClosed k := IsAlgClosure.isAlgClosed (ZMod p)
  let S := {z : k | algebraMap K A t = (z : A)}
  have h : S.Subsingleton := fun a ha b hb ↦ Subtype.ext (Eq.trans (Eq.symm ha) hb)
  have : Infinite ↥(Sᶜ : Set k) := h.finite.infinite_compl.to_subtype
  let f := Infinite.natEmbedding ↥(Sᶜ : Set k)
  let c : ℕ ↪ k := f.trans (Function.Embedding.subtype _)
  let a (n : ℕ) : C := ⟨(c n : A), subset_adjoin K _ (c n).property⟩
  have hn (n) : algebraMap K C t - a n ≠ 0 := by
    intro he
    exact (f n).property (congrArg Subtype.val (sub_eq_zero.mp he))
  exact ⟨c, fun n ↦ Units.mk0 _ (hn n), fun _ ↦ rfl⟩

variable [Algebra.EssFiniteType (ZMod p) L]
    (F : IntermediateField (ZMod p) L)
    {u : Ultrafilter ι} (Z : ι → ValuationSubring B)

/-- After passing to a subsequence, each ratio to a common translate
has a representative on the other side which specializes to a nonzero
relative constant on almost every fibre. -/
theorem constant_ratio_sequence
    (ha : Algebra.IsAlgebraic
      (ResidueField (((limitRing u Z).comap (algebraMap L B)).comap (algebraMap F L)))
      (ResidueField ((limitRing u Z).comap (algebraMap L B))))
    (f : Classes ℓ C ≃* Classes ℓ D) (t : K) :
    ∃ c : ℕ ↪ k, ∀ n, ∀ᶠ i in u, ∃ (x : (C)ˣ) (y : (D)ˣ),
      algebraMap C A x = (algebraMap K A t - (c n : A)) / (algebraMap K A t - (c 0 : A)) ∧
      f (classOf ℓ x) = classOf ℓ y ∧ ConstantUnit F (Z i) (algebraMap D B y) := by
  obtain ⟨c, x, hx⟩ := nonzero_translates (p := p) (A := A) t
  choose y hy using fun n ↦ classOf_surjective ℓ (f (classOf ℓ (x n)))
  obtain ⟨g, a, hb⟩ := constant_unit_subsequence F Z ha D ℓ y
  refine ⟨g.trans c, fun n ↦ ?_⟩
  filter_upwards [hb n] with i hi
  refine ⟨x (g n) / x (g 0), _, ?_, map_classOf_div_mul_pow (hy _).symm
    (hy _).symm (a n), hi⟩
  rw [Units.val_div_eq_div_val, map_div₀, hx, hx]
  rfl

end Nyll.NeukirchUchida.Positive

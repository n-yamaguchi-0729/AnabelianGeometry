/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Horizontal.Bounded
public import Nyll.NeukirchUchida.KummerMap.Classes

/-!
# Lifting finite Kummer approximations to field elements

Approximations for different finite collections of exponents may initially
use different elements. Boundedness supplies a common representative, and
separation by powers forces multiplicativity of the resulting assignment.
-/

@[expose] public section

namespace Nyll.NeukirchUchida.Horizontal

open Filter Height IsLocalRing KummerMap

variable {D K ι : Type*} [Field D] [Field K] [CharZero K]
    (F : Filter ι) (V : ι → ValuationSubring K) [∀ i, NumberField (ResidueField (V i))]

/-- Finite simultaneous lifts in a fixed finite-dimensional rational space,
with a height bound allowed to vary from one horizontal place to another. -/
def BoundedLift (p : ∀ n : ℕ, n ≠ 0 → Classes n K) : Prop :=
  ∃ s : Set Kˣ, (Submodule.span ℚ (Units.val '' s)).FG ∧
    (∀ᶠ i in F, ∃ B : ℝ, ∀ a : V i, (a : K) ∈ Units.val '' s →
      mulHeight₁ (residue _ a) ≤ B) ∧
    ∀ t : Finset ℕ, ∃ x ∈ s, ∀ n ∈ t, ∀ hn : n ≠ 0, p n hn = classOf n x

variable {F V} {p : ∀ n : ℕ, n ≠ 0 → Classes n K}

/-- Constant representatives satisfy the bounds at every collection of places. -/
theorem boundedLift_of_rep {x : Kˣ} (hx : ∀ n hn, p n hn = classOf n x) :
    BoundedLift F V p := by
  refine ⟨{x}, Submodule.fg_span ((Set.finite_singleton _).image _), ?_,
    fun _ ↦ ⟨x, rfl, fun n _ ↦ hx n⟩⟩
  refine Eventually.of_forall fun i ↦ ?_
  by_cases h : (x : K) ∈ V i
  · refine ⟨mulHeight₁ (residue (V i) ⟨x, h⟩), fun a ha ↦ ?_⟩
    simp only [Set.image_singleton, Set.mem_singleton_iff] at ha
    rw [show a = ⟨x, h⟩ from Subtype.ext ha]
  refine ⟨0, fun a ha ↦ False.elim (h ?_)⟩
  simp only [Set.image_singleton, Set.mem_singleton_iff] at ha
  exact ha ▸ a.property

/-- A single element realizes all the power classes of a bounded system. -/
theorem BoundedLift.exists_rep [F.NeBot] (h : BoundedLift F V p)
    (hint : ∀ x : K, ∀ᶠ i in F, x ∈ V i) :
    ∃ x : Kˣ, ∀ n hn, p n hn = classOf n x := by
  classical
  obtain ⟨s, hs, hb, ht⟩ := h
  have hfin := (finite_of_bounded_reductions hint hs hb).of_finite_image
    Units.val_injective.injOn
  by_contra! h
  choose n hn hne using h
  obtain ⟨x, hx, he⟩ := ht (hfin.toFinset.image n)
  exact hne x (he _ (Finset.mem_image_of_mem _ (hfin.mem_toFinset.mpr hx)) (hn x))

variable [Algebra.EssFiniteType ℚ K]

/-- Power classes jointly separate units of a finitely generated field. -/
theorem units_ext {x y : Kˣ} (h : ∀ n : ℕ, n ≠ 0 → classOf n x = classOf n y) :
    x = y := by
  apply div_eq_one.mp
  apply Units.ext
  refine eq_one_of_powers (x / y).ne_zero fun n hn ↦ ?_
  obtain ⟨a, ha⟩ := QuotientGroup.eq_iff_div_mem.mp (h n hn)
  exact ⟨a, (Units.val_pow_eq_pow_val a n).symm.trans (congrArg Units.val ha)⟩

/-- Bounded power-class data lift to a unique multiplicative map on units. -/
theorem existsUnique_units_of_bounded [F.NeBot] (hint : ∀ x : K, ∀ᶠ i in F, x ∈ V i)
    (q : ∀ n : ℕ, n ≠ 0 → Dˣ →* Classes n K)
    (h : ∀ x : Dˣ, BoundedLift F V (fun n hn ↦ q n hn x)) :
    ∃! σ : Dˣ →* Kˣ, ∀ (x : Dˣ) n hn, q n hn x = classOf n (σ x) := by
  choose f hf using fun x ↦ (h x).exists_rep hint
  let σ : Dˣ →* Kˣ :=
    { toFun := f
      map_one' := units_ext fun n hn ↦ by rw [← hf _ n hn, map_one, map_one]
      map_mul' := fun x y ↦ units_ext fun n hn ↦ by
        rw [map_mul, ← hf _ n hn, ← hf _ n hn, ← hf _ n hn, map_mul] }
  refine ⟨σ, hf, fun g hg ↦ MonoidHom.ext fun x ↦ units_ext fun n hn ↦ ?_⟩
  exact (hg x n hn).symm.trans (hf x n hn)

end Nyll.NeukirchUchida.Horizontal

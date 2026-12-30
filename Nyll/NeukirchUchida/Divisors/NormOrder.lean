/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Divisors.RamificationOrder
public import Nyll.NeukirchUchida.Horizontal.NormConjugates

/-! # Orders of a norm from simultaneous unit representatives -/

@[expose] public section

namespace Nyll.NeukirchUchida.Divisors

open Horizontal KummerMap WithZero

variable {R F E A : Type*} [Field R] [Field F] [Field E] [Field A] [CharZero A]
    [Algebra R F] [Algebra R E] [Algebra F A] [Algebra E A]
    {ι : Type*} [Fintype ι]

/-- A system of power classes is unramified at a place if every
representative can be made a unit by multiplying by a power. -/
def UnitClasses (p : ∀ n : ℕ, n ≠ 0 → Classes n F) (V : ValuationSubring F) : Prop :=
  ∀ n hn, ∀ y : Fˣ, p n hn = classOf n y → ∃ a : Fˣ, y * a ^ n ∈ V.unitGroup

variable {v : Valuation R ℤᵐ⁰} {w : Valuation E ℤᵐ⁰} {U : ValuationSubring A}
    {p : ∀ n : ℕ, n ≠ 0 → Classes n F}
    {σ : ι → F →+* E} {g : ι → Gal(A/ℚ)}

private theorem unit_product
    (hnorm : ∀ x : F, algebraMap R E (Algebra.norm R x) = ∏ i, σ i x)
    (hg : ∀ i x, algebraMap E A (σ i x) = g i (algebraMap F A x))
    (hw : U.comap (algebraMap E A) = w.valuationSubring)
    (h : ∀ i, UnitClasses p ((U.comap (g i).toRingEquiv.toRingHom).comap (algebraMap F A)))
    {m : ℕ} {hm : m ≠ 0} {y : Fˣ} (hy : p m hm = classOf m y) :
    ∃ a : Eˣ, w (algebraMap R E (Algebra.norm R (y : F)) * (a : E) ^ m) = 1 := by
  choose b hb using fun i ↦ h i m hm y hy
  let a := ∏ i, Units.map (σ i).toMonoidHom (b i)
  have ha : (a : E) = ∏ i, σ i (b i) := map_prod (Units.coeHom E) _ _
  refine ⟨a, ?_⟩
  rw [hnorm, ha, ← Finset.prod_pow, ← Finset.prod_mul_distrib, map_prod]
  apply Finset.prod_eq_one
  intro i _
  have he : (U.comap (g i).toRingEquiv.toRingHom).comap (algebraMap F A) =
      w.valuationSubring.comap (σ i) := by
    rw [← hw, ValuationSubring.comap_comap, ValuationSubring.comap_comap]
    exact congrArg U.comap (RingHom.ext fun x ↦ (hg i x).symm)
  have hu := hb i
  rw [he, ValuationSubring.mem_unitGroup_iff] at hu
  have hh := (w.isEquiv_valuation_valuationSubring).eq_one_iff_eq_one.mpr
    ((w.valuationSubring.valuation_comap_isEquiv (σ i)).eq_one_iff_eq_one.mpr hu)
  simpa only [Units.val_mul, Units.val_pow_eq_pow_val, map_mul, map_pow] using! hh

/-- For each prime one may change the exponent separately. Coherence
brings the resulting representative back to the original power class. -/
theorem norm_order (π : R) (hπ : v π = exp (-1))
    (he : w.valuationSubring.comap (algebraMap R E) = v.valuationSubring)
    (hnorm : ∀ x : F, algebraMap R E (Algebra.norm R x) = ∏ i, σ i x)
    (hg : ∀ i x, algebraMap E A (σ i x) = g i (algebraMap F A x))
    (hw : U.comap (algebraMap E A) = w.valuationSubring)
    (hp : ∀ m n hm hn (d : m ∣ n), reduce d (p n hn) = p m hm)
    (h : ∀ i, UnitClasses p ((U.comap (g i).toRingEquiv.toRingHom).comap (algebraMap F A))) :
    ∀ n hn, ∀ x : Rˣ, normClasses R p n hn = classOf n x → (n : ℤ) ∣ log (v x) := by
  obtain ⟨e, he₀, hdown⟩ := order_downstairs π hπ he
  intro n hn x hx
  have hm := mul_ne_zero hn he₀
  obtain ⟨y, hy⟩ := classOf_surjective (n * e) (p _ hm)
  obtain ⟨a, ha⟩ := unit_product hnorm hg hw h hy.symm
  refine dvd_of_class_eq (b := Units.map (Algebra.norm R) y) ?_ (hdown n _ a ha)
  rw [← hx, normClasses, ← hp n _ hn hm (dvd_mul_right n e), ← hy, reduce_classOf,
    classNorm_classOf]

end Nyll.NeukirchUchida.Divisors

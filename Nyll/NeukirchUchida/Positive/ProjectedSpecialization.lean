/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.RadicalSpecialization
public import Mathlib.FieldTheory.PurelyInseparable.PerfectClosure

/-! # Projecting simultaneous norm specializations in an arbitrary overfield -/

public section

namespace Nyll.NeukirchUchida.Positive

open IntermediateField GaloisCohomology

variable {p : ℕ} [Fact p.Prime] {R T E : Type*} [Field R] [Field T] [Field E]
    [Algebra R E] [Algebra (ZMod p) R]

private theorem power_in_subfield [Algebra R T] [Algebra T E] [IsScalarTower R T E]
    {n : ℕ} (x : Tˣ) (h : ∃ z ∈ perfectClosure R E, algebraMap T E (x : T) = z ^ n) :
    ∃ (s : ℕ) (z : Tˣ), x ^ p ^ s = z ^ n := by
  have : CharP R p := charP_of_injective_ringHom (algebraMap (ZMod p) R).injective p
  obtain ⟨z, hz, he⟩ := h
  obtain ⟨s, w, hw⟩ := (mem_perfectClosure_iff_pow_mem p).mp hz
  have hh : (x : T) ^ p ^ s = algebraMap R T w ^ n := by
    apply (algebraMap T E).injective
    rw [map_pow, map_pow, ← IsScalarTower.algebraMap_apply, hw, he, pow_right_comm]
  by_cases hn : n = 0
  · refine ⟨s, 1, Units.ext ?_⟩
    simpa only [hn, Units.val_pow_eq_pow_val, pow_zero, Units.val_one] using hh
  have hne : algebraMap R T w ≠ 0 := by
    intro h0
    rw [h0, zero_pow hn] at hh
    exact pow_ne_zero _ x.ne_zero hh
  refine ⟨s, Units.mk0 _ hne, Units.ext ?_⟩
  simpa only [Units.val_pow_eq_pow_val, Units.val_mk0] using hh

variable {Ω ι M : Type*} [Field Ω] [Algebra (ZMod p) Ω] [IsAlgClosure (ZMod p) Ω]
    [Algebra.EssFiniteType (ZMod p) R] [Algebra (ZMod p) E]
    [Fintype ι] [AddCommGroup M]

open scoped Classical in
/-- It suffices that the norm representatives lie in a field of finite type.
Neither the coordinates nor the radicals need lie in that field. -/
theorem projected_specialization (a : ℕ → M) (b : M) (D : ℕ)
    (v : M →ₗ[ℤ] Additive Rˣ) (y : ι → Eˣ) (g : ι → Ω ≃+* Ω) (e : Ω ≃+* Ω)
    (m : ℕ) (r : ι → ℕ)
    (hs : ∀ n : ℕ, p.Coprime n → ∀ u : ι → ℕ,
      (∀ i, ∀ z : Ω, z ^ n = 1 → g i z = z ^ u i) →
      ∃ z ∈ perfectClosure R E,
        (∏ i, (y i : E) ^ u i) / algebraMap R E ((v (a n)).toMul : R) = z ^ n)
    (ht : ∀ (f : M →ₗ[ℤ] ℤ) (t : ι → ℤ),
      (∀ n : ℕ, p.Coprime n → ∀ ζ : Ωˣ, ζ ^ n = 1 →
        ζ ^ f (a n) = ∏ i, Units.map (g i).toRingHom.toMonoidHom ζ ^ t i) →
      f b * (p : ℤ) ^ m =
        (∑ i ∈ Finset.univ.filter (fun i ↦ SameFrobeniusOrbit p (g i) e),
          (p : ℤ) ^ r i * t i) * (D : ℤ)) :
    IsAlgebraic (ZMod p)
      (algebraMap R E ((v b).toMul : R) ^ p ^ m /
        (∏ i ∈ Finset.univ.filter (fun i ↦ SameFrobeniusOrbit p (g i) e),
          (y i : E) ^ p ^ r i) ^ D) := by
  let F := IntermediateField.adjoin R (Set.range fun i ↦ (y i : E))
  have : Algebra.EssFiniteType R F := essFiniteType_iff.mpr (fg_adjoin_of_finite
    (Set.finite_range _))
  have : Algebra.EssFiniteType (ZMod p) F := Algebra.EssFiniteType.comp (ZMod p) R F
  let w := (Units.map (algebraMap R F).toMonoidHom).toAdditive.toIntLinearMap.comp v
  have hw (x : M) : algebraMap F E ((w x).toMul : F) =
      algebraMap R E ((v x).toMul : R) := (IsScalarTower.algebraMap_apply R F E _).symm
  let Y (i : ι) : Fˣ := Units.mk0 (⟨y i, subset_adjoin R _ (Set.mem_range_self i)⟩ : F)
    (fun he ↦ (y i).ne_zero (congrArg Subtype.val he))
  have hy (i : ι) : algebraMap F E (Y i : F) = (y i : E) := rfl
  have hs' (n : ℕ) (hn : p.Coprime n) (u : ι → ℕ)
      (hu : ∀ i, ∀ z : Ω, z ^ n = 1 → g i z = z ^ u i) :
      ∃ (s : ℕ) (z : Fˣ), ((∏ i, Y i ^ u i) / (w (a n)).toMul) ^ p ^ s = z ^ n := by
    apply power_in_subfield (R := R) (E := E)
    simpa only [Units.val_div_eq_div_val, Units.coe_prod, Units.val_pow_eq_pow_val,
      map_div₀, map_prod, map_pow, hy, hw] using hs n hn u hu
  have h := algebraic_of_product_tests a b D w Y g e m r hs' ht
  have h' := h.algHom (IsScalarTower.toAlgHom (ZMod p) F E)
  have hc (x : F) : IsScalarTower.toAlgHom (ZMod p) F E x = algebraMap F E x := rfl
  simpa only [hc, Units.val_div_eq_div_val, Units.coe_prod,
    Units.val_pow_eq_pow_val, map_div₀, map_prod, map_pow, hy, hw] using h'

end Nyll.NeukirchUchida.Positive

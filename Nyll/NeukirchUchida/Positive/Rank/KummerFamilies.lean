/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.Rank.RadicalCharacters

/-! # Transport of arbitrary finite families of Kummer monomials -/

public section

namespace Nyll.NeukirchUchida.Positive

open Nyll.NeukirchUchida.Cyclotomic KummerTheory

variable {K A : Type*} [Field K] [Field A] [Algebra K A]
    {ℓ d : ℕ} {ζ : Aˣ}

/-- A monomial in radicals is a radical of the same monomial in the base. -/
theorem monomial_power {u : Fin d → A} {a : Fin d → Kˣ}
    (hu : ∀ i, u i ^ ℓ = algebraMap K A (a i)) (e : Fin d → ℤ) :
    (∏ i, u i ^ e i) ^ ℓ = algebraMap K A (∏ i, a i ^ e i : Kˣ) := by
  rw [← Finset.prod_pow, Units.coe_prod, map_prod]
  refine Finset.prod_congr rfl (fun i _ ↦ ?_)
  rw [Units.val_zpow_eq_zpow_val, map_zpow₀, ← zpow_natCast, ← zpow_mul, mul_comm,
    zpow_mul, zpow_natCast, hu]

private theorem fixed_monomial (hζ : IsPrimitiveRoot ζ ℓ) (g : Gal(A/K))
    {u : Fin d → A} (hu : ∀ i, u i ≠ 0) {a : Fin d → ZMod ℓ}
    (ha : ∀ i, g (u i) = (primitiveRootCoordinate hζ (a i) : A) * u i)
    (e : Fin d → ℤ) :
    g (∏ i, u i ^ e i) = ∏ i, u i ^ e i ↔ ∑ i, e i • a i = 0 := by
  let f := primitiveRootCoordinateAddHom hζ
  have he : primitiveRootCoordinate hζ (∑ i, e i • a i) =
      ∏ i, primitiveRootCoordinate hζ (a i) ^ e i := by
    change (f (∑ i, e i • a i)).toMul = _
    simp only [map_sum, map_zsmul, toMul_sum, toMul_zsmul]
    rfl
  have h₀ : primitiveRootCoordinate hζ 0 = 1 :=
    congrArg Additive.toMul (map_zero f)
  have hn : (∏ i, u i ^ e i) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ zpow_ne_zero _ (hu i)
  rw [map_prod]
  simp only [map_zpow₀, ha, mul_zpow, Finset.prod_mul_distrib]
  rw [mul_eq_right₀ hn]
  simp only [← Units.val_zpow_eq_zpow_val, ← Units.coe_prod, ← he]
  exact ⟨fun h ↦ primitiveRootCoordinate_injective hζ ((Units.ext h).trans h₀.symm),
    fun h ↦ by rw [h, h₀, Units.val_one]⟩

variable [NeZero ℓ] [IsAlgClosure K A]

private theorem unit_character (hζ : IsPrimitiveRoot ζ ℓ)
    (hf : ∀ g : Gal(A/K), Fixes g ℓ) (a : Kˣ) :
    ∃ (u : A) (c : Gal(A/K) → ZMod ℓ), u ≠ 0 ∧ u ^ ℓ = algebraMap K A a ∧
      Continuous c ∧ (∀ g h, c (g * h) = c g + c h) ∧
        ∀ g : Gal(A/K), g u = (primitiveRootCoordinate hζ (c g) : A) * u := by
  have : IsAlgClosed A := IsAlgClosure.isAlgClosed K
  obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap K A a) (NeZero.pos ℓ)
  have hn : u ≠ 0 := by
    intro e
    rw [e, zero_pow (NeZero.ne ℓ)] at hu
    exact (map_ne_zero _).mpr a.ne_zero hu.symm
  obtain ⟨c, hc⟩ := character_of_radical hζ hf hn hu
  exact ⟨u, c, hn, hu, hc⟩

variable {L B : Type*} [Field L] [Field B] [Algebra L B] [IsAlgClosure L B]
    {ξ : L} {z : K}

local notation "T" => separableClosure L B

/-- Transport a finite family of radicals, keeping the action on all
signed monomials. No relation between the two prime roots is needed. -/
theorem transport_monomials (φ : Gal(A/K) ≃ₜ* Gal(B/L))
    (hz : IsPrimitiveRoot z ℓ) (hξ : IsPrimitiveRoot ξ ℓ) (a : Fin d → Kˣ) :
    ∃ (u : Fin d → A) (v : Fin d → B) (b : Fin d → Lˣ),
      (∀ i, u i ^ ℓ = algebraMap K A (a i)) ∧
      (∀ i, v i ^ ℓ = algebraMap L B (b i)) ∧
      ∀ (g : Gal(A/K)) (e : Fin d → ℤ),
        g (∏ i, u i ^ e i) = ∏ i, u i ^ e i ↔
          φ g (∏ i, v i ^ e i) = ∏ i, v i ^ e i := by
  obtain ⟨⟨r, hr⟩, hf⟩ := fixed_coordinates (A := A) hz
  obtain ⟨⟨w, hw⟩, ht⟩ := fixed_coordinates (A := T) hξ
  choose u c hu ha hc hm he using fun i ↦ unit_character hr hf (a i)
  let ψ := φ.trans (separableGalois L B)
  choose v y hv hy h using fun i ↦ radical_of_character hw ht (c i ∘ ψ.symm)
    ((hc i).comp ψ.symm.continuous_toFun)
    (fun g s ↦ by rw [Function.comp_apply, map_mul, hm]; rfl)
  have hy₀ (i : Fin d) : y i ≠ 0 := by
    intro e
    have hh := hy i
    rw [e, map_zero] at hh
    exact pow_ne_zero _ (hv i) hh
  let b (i : Fin d) := Units.mk0 (y i) (hy₀ i)
  let j := algebraMap T B
  refine ⟨u, j ∘ v, b, ha, fun i ↦ ?_, fun g e ↦ ?_⟩
  · rw [Function.comp_apply, ← map_pow, hy]
    rfl
  have hv' (i : Fin d) : ψ g (v i) = (primitiveRootCoordinate hw (c i g) : T) * v i := by
    rw [h, Function.comp_apply, ψ.symm_apply_apply]
  have hm' : (∏ i, (j ∘ v) i ^ e i) = j (∏ i, v i ^ e i) := by
    simp only [map_prod, map_zpow₀, Function.comp_apply]
  rw [fixed_monomial hr g hu (fun i ↦ he i g),
    ← fixed_monomial hw (ψ g) hv hv', hm', ← j.injective.eq_iff]
  exact iff_of_eq (congrArg (fun x ↦ x = j (∏ i, v i ^ e i))
    (separableGalois_apply L B (φ g) (∏ i, v i ^ e i)))

end Nyll.NeukirchUchida.Positive

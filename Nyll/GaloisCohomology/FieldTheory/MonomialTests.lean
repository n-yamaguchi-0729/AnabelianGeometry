/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.GaloisCohomology.FieldTheory.AutomorphismProducts
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Localization
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.Tactic.Ring

/-! # Simultaneous monomial representations from separating linear forms -/

public section

universe u

open Module

namespace GaloisCohomology

variable (Ω : Type u) [Field Ω] (p : ℕ) {M : Type*} [AddCommGroup M] (a : ℕ → M)
    (ht : ∀ b : M, b ≠ 0 → ∃ (f : M →ₗ[ℤ] ℤ) (w : Ωˣ →* Ωˣ) (k : ℕ),
      f b ≠ 0 ∧ w ∈ automorphismProducts Ω ∧ k ≠ 0 ∧
        ∀ n : ℕ, p.Coprime n → ∀ ζ : Ωˣ, ζ ^ n = 1 → ζ ^ ((k : ℤ) * f (a n)) = w ζ)

private def projectTest (f : M →ₗ[ℤ] ℤ) (b x : M) : f.ker :=
  ⟨f b • x - f x • b, LinearMap.mem_ker.mpr (by
    rw [map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_comm, sub_self])⟩

include ht in
private theorem project_tests (f : M →ₗ[ℤ] ℤ) (b : M) (w : Ωˣ →* Ωˣ) (k : ℕ)
    (hw : w ∈ automorphismProducts Ω) (hk : k ≠ 0)
    (hf : ∀ n : ℕ, p.Coprime n → ∀ ζ : Ωˣ, ζ ^ n = 1 → ζ ^ ((k : ℤ) * f (a n)) = w ζ) :
    ∀ y : f.ker, y ≠ 0 → ∃ (g : f.ker →ₗ[ℤ] ℤ) (u : Ωˣ →* Ωˣ) (q : ℕ),
      g y ≠ 0 ∧ u ∈ automorphismProducts Ω ∧ q ≠ 0 ∧ ∀ n : ℕ, p.Coprime n →
        ∀ ζ : Ωˣ, ζ ^ n = 1 → ζ ^ ((q : ℤ) * g (projectTest f b (a n))) = u ζ := by
  intro y hy
  obtain ⟨g, u, q, hgy, hu, hq, hg⟩ := ht y.val fun h ↦ hy (Subtype.ext h)
  refine ⟨g.comp f.ker.subtype, u ^ ((k : ℤ) * f b) * w ^ (-((q : ℤ) * g b)),
    q * k, hgy, (automorphismProducts Ω).mul_mem
      ((automorphismProducts Ω).zpow_mem hu _) ((automorphismProducts Ω).zpow_mem hw _),
    mul_ne_zero hq hk, fun n hn ζ hζ ↦ ?_⟩
  change ζ ^ (((q * k : ℕ) : ℤ) * g (f b • a n - f (a n) • b)) =
    u ζ ^ ((k : ℤ) * f b) * w ζ ^ (-((q : ℤ) * g b))
  rw [← hg n hn ζ hζ, ← hf n hn ζ hζ, ← zpow_mul, ← zpow_mul, ← zpow_add,
    Nat.cast_mul, map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  congr 1
  ring

variable [Module.Finite ℤ M]

include ht in
/-- If each nonzero direction is detected by a linear form whose
values on roots of unity come from a monomial of automorphisms,
a single list of automorphisms works for all linear forms, after
clearing a common denominator. No compatibility of the tests or of
the representatives at distinct levels needs to be assumed. -/
theorem exists_monomial_of_linear_tests :
    ∃ (d r : ℕ) (v : Fin r → M) (g : Fin r → Ω ≃+* Ω), d ≠ 0 ∧
      ∀ (f : M →ₗ[ℤ] ℤ) (n : ℕ), p.Coprime n → ∀ ζ : Ωˣ, ζ ^ n = 1 →
        ζ ^ ((d : ℤ) * f (a n)) = ∏ i, Units.map (g i).toRingHom.toMonoidHom ζ ^ f (v i) := by
  induction mh : finrank ℤ M using Nat.strong_induction_on generalizing M with
  | ind m ih =>
    by_cases hz : ∀ x : M, x = 0
    · refine ⟨1, 0, fun _ ↦ 0, fun _ ↦ RingEquiv.refl Ω, one_ne_zero, fun f n _ ζ _ ↦ ?_⟩
      rw [hz (a n), map_zero, mul_zero, zpow_zero, Fintype.prod_empty]
    obtain ⟨x, hx⟩ := not_forall.mp hz
    obtain ⟨f, w, k, hfx, hw, hk, hf⟩ := ht x hx
    obtain ⟨b, hb⟩ : ∃ b : M, 0 < f b := by
      rcases hfx.lt_or_gt with h | h
      · exact ⟨-x, by rw [map_neg]; exact neg_pos.mpr h⟩
      exact ⟨x, h⟩
    have hlt : finrank ℤ f.ker < m := by
      have hpos : 0 < finrank ℤ (LinearMap.range f) :=
        finrank_pos_iff_exists_ne_zero.mpr
          ⟨⟨f x, x, rfl⟩, fun h ↦ hfx (congrArg Subtype.val h)⟩
      rw [← mh, ← f.finrank_range_add_finrank_ker]
      exact Nat.lt_add_of_pos_left hpos
    obtain ⟨d, r, v, g, hd, hv⟩ := ih _ hlt (fun n ↦ projectTest f b (a n))
      (project_tests Ω p a ht f b w k hw hk hf) rfl
    obtain ⟨s, g', e, he⟩ := exists_automorphism_product hw
    have hm : (f b).toNat ≠ 0 := by omega
    refine ⟨d * k * (f b).toNat, r + s, Fin.append (fun i ↦ (k : ℤ) • (v i).val)
      (fun j ↦ ((d : ℤ) * e j) • b), Fin.append g g',
      mul_ne_zero (mul_ne_zero hd hk) hm, fun l n hn ζ hζ ↦ ?_⟩
    have hsplit : ζ ^ (((d * k * (f b).toNat : ℕ) : ℤ) * l (a n)) =
        (ζ ^ ((d : ℤ) * l.comp f.ker.subtype (projectTest f b (a n)))) ^ (k : ℤ) *
        (ζ ^ ((k : ℤ) * f (a n))) ^ ((d : ℤ) * l b) := by
      rw [← zpow_mul, ← zpow_mul, ← zpow_add, Nat.cast_mul, Nat.cast_mul,
        Int.toNat_of_nonneg hb.le]
      congr 1
      change _ = ((d : ℤ) * l (f b • a n - f (a n) • b)) * (k : ℤ) + _
      rw [map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      ring
    rw [hsplit, hv _ n hn ζ hζ, hf n hn ζ hζ, he, ← Finset.prod_zpow,
      ← Finset.prod_zpow, Fin.prod_univ_add]
    simp only [Fin.append_left, Fin.append_right, map_smul, smul_eq_mul]
    apply congrArg₂ (· * ·)
    · apply Finset.prod_congr rfl
      intro i _
      rw [← zpow_mul, mul_comm]
      rfl
    apply Finset.prod_congr rfl
    intro j _
    rw [← zpow_mul]
    congr 1
    ring

end GaloisCohomology

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Divisors.ClassGroup.ClassGroup
public import Nyll.AlgebraicCurves.FunctionFields.Transcendence.CurveOver

/-!
# Degree Arithmetic
-/

@[expose] public section

section

/-!
Compute the degree of a divisor as a sum of weighted coefficients.
-/

section ProofImplementation

namespace AlgebraicCurves.Divisors.Proofs.Divisor_degree_eq_sum

open IsDedekindDomain WithZero IsLocalRing

open AlgebraicCurve in
theorem _root_.AlgebraicCurve.Divisor.degree_eq_sum {K F : Type*} [Field K] [Field F] [Algebra K
    F] (D : Divisor K F) :
    Divisor.degree D = ∑ v ∈ D.support, D v * (v.deg : ℤ) :=
  rfl
end AlgebraicCurves.Divisors.Proofs.Divisor_degree_eq_sum
end ProofImplementation

end

section

namespace AlgebraicCurves.Divisors.Proofs.Divisor_degree_eq_sum_support

open AlgebraicCurve

theorem _root_.AlgebraicCurve.Divisor.degree_eq_sum_support {K F : Type*} [Field K] [Field F]
    [Algebra K F] (D : Divisor K F) :
    Divisor.degree D = ∑ v ∈ D.support, D v * (v.deg : ℤ) :=
  rfl

end AlgebraicCurves.Divisors.Proofs.Divisor_degree_eq_sum_support

end

section

/-! An effective divisor has nonnegative degree. -/

open AlgebraicCurve Module

theorem _root_.AlgebraicCurve.Divisor.degree_nonneg_of_nonneg {K F : Type*} [Field K] [Field F]
  [Algebra K F] [IsCurveOver K F]
    {D : Divisor K F} (hD : ∀ v, 0 ≤ D v) : 0 ≤ Divisor.degree D := by
  rw [Divisor.degree_eq_sum]
  exact Finset.sum_nonneg fun v _ => mul_nonneg (hD v) (Int.natCast_nonneg _)

end

section

/-!
# Divisor degree map Domain filter add degree map Domain filter eq degree of deg eq one
-/

section ProofImplementation

namespace AlgebraicCurves.Divisors.Proofs
namespace Divisor_degree_mapDomain_filter_add_degree_mapDomain_filter_eq_degree_of_deg_eq_one

open AlgebraicCurve

namespace FibreDegree

/-- The unweighted sum of the coefficients of a finitely supported integer-valued function. -/
def tmass {X : Type*} (D : X →₀ ℤ) : ℤ := ∑ x ∈ D.support, D x

theorem tmass_add {X : Type*} (D₁ D₂ : X →₀ ℤ) : tmass (D₁ + D₂) = tmass D₁ + tmass D₂ :=
  map_add (Finsupp.liftAddHom fun _ : X => AddMonoidHom.id ℤ) D₁ D₂

theorem tmass_mapDomain {X Y : Type*} (r : X → Y) (D : X →₀ ℤ) :
    tmass (Finsupp.mapDomain r D) = tmass D := by
  change (Finsupp.mapDomain r D).sum (fun _ m => m) = D.sum (fun _ m => m)
  exact Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl)

theorem degree_eq_tmass {K₀ F₀ : Type*} [Field K₀] [Field F₀] [Algebra K₀ F₀]
    (h : ∀ v : Place K₀ F₀, v.deg = 1) (D : Divisor K₀ F₀) : D.degree = tmass D := by
  rw [Divisor.degree_eq_sum, tmass]
  exact Finset.sum_congr rfl fun v _ => by rw [h v, Nat.cast_one, mul_one]

end FibreDegree

end Divisor_degree_mapDomain_filter_add_degree_mapDomain_filter_eq_degree_of_deg_eq_one
end AlgebraicCurves.Divisors.Proofs

namespace AlgebraicCurve.Divisor

open _root_.AlgebraicCurves.Divisors.Proofs in
open Divisor_degree_mapDomain_filter_add_degree_mapDomain_filter_eq_degree_of_deg_eq_one in
open AlgebraicCurve in
theorem degree_mapDomain_filter_add_degree_mapDomain_filter_eq_degree_of_deg_eq_one
    {K F K' F' : Type*} [Field K] [Field F] [Algebra K F] [Field K'] [Field F'] [Algebra K' F']
    (hdeg : ∀ v : Place K F, v.deg = 1) (hdeg' : ∀ w : Place K' F', w.deg = 1)
    (r₁ r₂ : Place K F → Place K' F') (p₁ p₂ : Place K F → Prop) [DecidablePred p₁] [DecidablePred
      p₂]
    (hdisj : ∀ V, p₁ V → ¬ p₂ V)
    (E : Divisor K F) (hE : ∀ V ∈ E.support, p₁ V ∨ p₂ V) :
    Divisor.degree (Finsupp.mapDomain r₁ (E.filter p₁)) + Divisor.degree (Finsupp.mapDomain r₂
      (E.filter p₂)) = E.degree := by
  have hcomplement :
      E.support.filter p₂ = E.support.filter (fun V => ¬p₁ V) := by
    ext V
    simp only [Finset.mem_filter]
    exact ⟨fun ⟨hV, h₂⟩ => ⟨hV, fun h₁ => hdisj V h₁ h₂⟩,
      fun ⟨hV, hn⟩ => ⟨hV, (hE V hV).resolve_left hn⟩⟩
  have hsum :
      FibreDegree.tmass (E.filter p₂) = FibreDegree.tmass (E.filter (fun V => ¬p₁ V)) := by
    change (E.filter p₂).sum (fun _ m => m) = (E.filter (fun V => ¬p₁ V)).sum (fun _ m => m)
    rw [Finsupp.sum_filter_index, Finsupp.sum_filter_index, Finsupp.support_filter,
      Finsupp.support_filter, hcomplement]
  rw [FibreDegree.degree_eq_tmass hdeg', FibreDegree.degree_eq_tmass hdeg',
    FibreDegree.degree_eq_tmass hdeg, FibreDegree.tmass_mapDomain, FibreDegree.tmass_mapDomain,
    hsum, ← FibreDegree.tmass_add, Finsupp.filter_add_filter_not]
end AlgebraicCurve.Divisor
end ProofImplementation

end

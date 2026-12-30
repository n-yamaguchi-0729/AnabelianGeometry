/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.ArithmeticPlaces.AbsoluteRestriction
public import Nyll.NeukirchUchida.ArithmeticPlaces.IntegralCenter
public import Nyll.NeukirchUchida.ArithmeticPlaces.LocalDensity

/-!
# The image of local restriction

A stabilizer preserves the strict unit ball on the global closure. It must
therefore fix each global element mapping into the completed base, by
density of the base field. Galois correspondence gives the reverse
inclusion in the image of local restriction.
-/

public section

namespace Nyll.NeukirchUchida.ArithmeticPlaces

open NumberField MulAction
open scoped Pointwise

variable {K L A B : Type*} [Field K] [Field A] [NormedField B]
    [Algebra K A] [CharZero A] [Algebra.IsAlgebraic ℚ A]
    [IsUltrametricDist B] (j : A →+* B)

private lemma stable_ball (hp : integralCenter j ≠ ⊥)
    {τ : Gal(A/K)} (hτ : τ ∈ stabilizer Gal(A/K) (integralCenter j))
    {x : A} (hx : ‖j x‖ < 1) : ‖j (τ x)‖ < 1 := by
  rw [norm_lt_one_iff_integral_fraction j hp] at hx ⊢
  obtain ⟨n, d, hn, hd, he⟩ := hx
  refine ⟨τ • n, τ • d, ?_, ?_, ?_⟩
  · simpa only [mem_stabilizer_iff.mp hτ] using
      (Ideal.smul_mem_pointwise_smul_iff (a := τ)).mpr hn
  · simpa only [mem_stabilizer_iff.mp hτ] using
      (Ideal.smul_mem_pointwise_smul_iff (a := τ)).not.mpr hd
  exact (map_mul τ x (d : A)).symm.trans (congrArg τ he)

variable [NontriviallyNormedField L]
    [Algebra K L] [NormedAlgebra L B]
    (hd : DenseRange (algebraMap K L))
    (hj : ∀ x : K, j (algebraMap K A x) = algebraMap L B (algebraMap K L x))

include hd hj in
private lemma stable_fixes (hp : integralCenter j ≠ ⊥)
    {τ : Gal(A/K)} (hτ : τ ∈ stabilizer Gal(A/K) (integralCenter j))
    (x : A) (hx : j x ∈ Set.range (algebraMap L B)) : τ x = x := by
  by_contra hn
  let r := dist (j (τ x)) (j x)
  have hr : 0 < r / 2 := half_pos (dist_pos.mpr (j.injective.ne hn))
  obtain ⟨a, ha⟩ := hd.exists_mem_open
    (show IsOpen {z : L | 0 < ‖z‖ ∧ ‖z‖ < r / 2} from
      (isOpen_lt continuous_const continuous_norm).inter
        (isOpen_lt continuous_norm continuous_const))
    (NormedField.exists_norm_lt L hr)
  let u := algebraMap K A a
  have hu : 0 < ‖j u‖ ∧ ‖j u‖ < r / 2 := by
    unfold u
    rw [hj, norm_algebraMap']
    exact ha
  obtain ⟨y, hy⟩ := hx
  obtain ⟨b, hb⟩ := Metric.denseRange_iff.mp hd y _ hu.1
  let z := algebraMap K A b
  have hz : dist (j x) (j z) < ‖j u‖ := by
    unfold z
    rw [← hy, hj, dist_eq_norm_sub, ← map_sub, norm_algebraMap', ← dist_eq_norm_sub]
    exact hb
  have hlt : ‖j ((x - z) / u)‖ < 1 := by
    rw [map_div₀, norm_div, div_lt_one hu.1, map_sub, ← dist_eq_norm_sub]
    exact hz
  have he := stable_ball j hp hτ hlt
  rw [map_div₀, map_sub, τ.commutes b, τ.commutes a, map_div₀,
    norm_div, div_lt_one hu.1, map_sub, ← dist_eq_norm_sub] at he
  have he' : dist (j (τ x)) (j z) < r / 2 := he.trans hu.2
  have hz' : dist (j z) (j x) < r / 2 := (dist_comm _ _).trans_lt (hz.trans hu.2)
  exact (dist_triangle (j (τ x)) (j z) (j x)).not_gt
    ((add_lt_add he' hz').trans_eq (add_halves r))

variable [IsUltrametricDist L] [CompleteSpace L] [IsGalois L B]
    (r : Gal(B/L) →ₜ* Gal(A/K)) (hr : ∀ σ x, j (r σ x) = σ (j x))

include hd hj hr in
omit [CharZero A] [Algebra.IsAlgebraic ℚ A] [IsUltrametricDist B] in
/-- A local Galois automorphism is determined by restriction to the global
algebraic closure, since that closure is dense. -/
theorem restriction_injective [IsAlgClosed A] : Function.Injective r := by
  have hc (σ : Gal(B/L)) : Continuous σ := by
    apply Isometry.continuous
    apply Isometry.of_dist_eq
    intro x y
    rw [dist_eq_norm_sub, ← map_sub, norm_galois_apply, dist_eq_norm_sub]
  intro σ τ he
  have eq : (σ : B → B) = τ := (denseRange_of_algebraic hd j hj).equalizer (hc σ) (hc τ)
    (funext fun x ↦ (hr σ x).symm.trans ((congrArg (fun g : Gal(A/K) ↦ j (g x)) he).trans
      (hr τ x)))
  exact AlgEquiv.ext (congrFun eq)

include hd hj hr in
/-- The image of local restriction is precisely the stabilizer of the
prime ideal obtained from the local norm. -/
theorem restriction_range [IsGalois K A] (hp : integralCenter j ≠ ⊥) :
    r.toMonoidHom.range = stabilizer Gal(A/K) (integralCenter j) := by
  apply le_antisymm
  · rintro _ ⟨σ, rfl⟩
    change r σ ∈ stabilizer Gal(A/K) (integralCenter j)
    rw [mem_stabilizer_iff]
    ext x
    rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem, ← map_inv, mem_integralCenter,
      mem_integralCenter]
    change ‖j (r (σ⁻¹) (x : A))‖ < 1 ↔ _
    rw [hr, norm_galois_apply]
  intro τ hτ
  exact mem_restriction_range r j hr τ (stable_fixes j hd hj hp hτ)

end Nyll.NeukirchUchida.ArithmeticPlaces

/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.ArithmeticProjection
public import Nyll.NeukirchUchida.Cyclotomic.ConjugateRatio

/-! # Kummer quotients detected by geometric stabilizers -/

public section

universe u

open IntermediateField Nyll.NeukirchUchida.Cyclotomic

namespace Nyll.NeukirchUchida.Positive

variable {K : Type u} {A : Type*} [Field K] [Field A] [Algebra K A]
    (k : Type*) [Field k] [Finite k] [Algebra k A]

/-- Over a finite field the geometric kernel is the common kernel
of all the actions on roots of unity. -/
theorem geometric_iff_fixes_torsion (g : Gal(A/K)) :
    g ∈ (constantExtension k K A).fixingSubgroup ↔ ∀ n : ℕ, 0 < n → Fixes g n := by
  rw [IntermediateField.mem_fixingSubgroup_iff]
  refine ⟨fun h _ hn z hz ↦ h z (root_mem_constantExtension hn hz), fun h x hx ↦ ?_⟩
  change x ∈ adjoin K (algebraicClosure k A : Set A) at hx
  induction hx using adjoin_induction with
  | mem x hx =>
    have hm : x ∈ separableClosure k A := mem_separableClosure_iff.mpr
      (PerfectField.separable_of_irreducible
        (minpoly.irreducible (mem_algebraicClosure_iff.mp hx).isIntegral))
    rcases (mem_constants_iff k x).mp hm with rfl | ⟨n, hn, he⟩
    · exact map_zero g
    exact h n hn x he
  | algebraMap c => exact g.commutes c
  | add x y _ _ hx hy => rw [map_add, hx, hy]
  | mul x y _ _ hx hy => rw [map_mul, hx, hy]
  | inv x _ hx => rw [map_inv₀, hx]

variable {L B : Type*} [Field L] [Field B] [Algebra L B] [IsAlgClosure K A] [IsAlgClosure L B]
    [Infinite K] [Infinite L] (l : Type*) [Field l] [Finite l] [Algebra k K] [Algebra l L]
    [IsScalarTower k K A] [Algebra.EssFiniteType k K] [Algebra.EssFiniteType l L]
    (φ : Gal(A/K) ≃ₜ* Gal(B/L))

local notation "G" => IntermediateField.fixingSubgroup (constantExtension k K A)

include l in
/-- Let the geometric point stabilizer of one radical fix a second
radical. Whenever an arithmetic automorphism fixes the first radicand,
the quotient of the second radical by its conjugate is fixed by the
geometric stabilizer of both radicands. No choices of roots of unity
or equivariance on the radicals are needed. -/
theorem ratio_fixed_of_geometric_stabilizer {n : ℕ} (hn : 0 < n) {u : B} {v : A}
    (h : ∀ s ∈ G, φ s u = u → s v = v)
    (g t : Gal(A/K)) (ht : t ∈ G) (hg : φ g (u ^ n) = u ^ n)
    (hu : φ t (u ^ n) = u ^ n) (hv : t (v ^ n) = v ^ n) :
    t (g v / v) = g v / v := by
  let _ : Algebra l B := ((algebraMap L B).comp (algebraMap l L)).toAlgebra
  have : IsScalarTower l L B := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have ht' := (geometric_iff_fixes_torsion k t).mp ht
  have htB := (geometric_iff_fixes_torsion l (φ t)).mp
    ((geometric_kernel_iff k l φ t).mp ht)
  obtain ⟨q, -, ha, hb⟩ := common_torsion_power k l φ g⁻¹ hn
  rw [map_inv] at hb
  have he := conjugation_of_fixed_power hb (htB n hn) hu hg
  have hc : g⁻¹ * t * g ∈ G := by
    apply (geometric_iff_fixes_torsion k _).mpr
    intro m hm z hz
    change g.symm (t (g z)) = z
    rw [ht' m hm _ (by rw [← map_pow, hz, map_one]), g.symm_apply_apply]
  have hs := (G).mul_mem ((G).inv_mem ((G).pow_mem ht q)) hc
  have he' : φ ((t ^ q)⁻¹ * (g⁻¹ * t * g)) u = u := by
    rw [map_mul, map_inv, map_pow, map_mul, map_mul, map_inv, AlgEquiv.mul_apply, he]
    exact (φ t ^ q).symm_apply_apply u
  apply (conjugation_iff_fixed_ratio ha (ht' n hn) hv).mp
  exact (t ^ q).symm_apply_eq.mp (h _ hs he')

end Nyll.NeukirchUchida.Positive

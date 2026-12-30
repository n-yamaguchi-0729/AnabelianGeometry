/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.RingTheory.Ideal.Norm.AbsNorm
public import Mathlib.RingTheory.Ideal.Pointwise
import Mathlib.Tactic.Ring

/-!
# The tame character of ideal inertia

Over a Dedekind domain the action of inertia on `P/P²` is multiplication
by a residue unit. The proof uses a generator modulo `P²` directly, without
passing to the local ring or its completion.
-/

public section

open scoped Pointwise

namespace Nyll.NeukirchUchida.LocalShape

variable {R G : Type*} [CommRing R] [Group G] [MulSemiringAction G R]
    {P : Ideal R}

theorem smul_mem_pow {g : G} (hg : g • P = P) {n : ℕ} {x : R}
    (hx : x ∈ P ^ n) : g • x ∈ P ^ n := by
  have h := Ideal.smul_mem_pointwise_smul g _ _ hx
  rwa [smul_pow', hg] at h

variable [IsDedekindDomain R] [P.IsPrime]

/-- A character of inertia with kernel the subgroup acting trivially on `P/P²`. -/
theorem exists_tame (hP : P ≠ ⊥) (hI : ∀ (g : G) (x : R), g • x - x ∈ P) :
    ∃ χ : G →* (R ⧸ P)ˣ, ∀ g, χ g = 1 ↔ ∀ x ∈ P, g • x - x ∈ P ^ 2 := by
  obtain ⟨π, hπ, hn⟩ := P.exists_mem_pow_notMem_pow_succ hP Ideal.IsPrime.ne_top' 1
  have hs (g : G) : g • P = P := P.inertia_le_stabilizer (M := G) (hI g)
  have hex (g : G) : ∃ d : R, g • π - π * d ∈ P ^ 2 := by
    obtain ⟨d, e, he, heq⟩ :=
      Ideal.exists_mul_add_mem_pow_succ hP π _ hπ hn (smul_mem_pow (hs g) hπ)
    exact ⟨d, by rw [← heq, add_sub_cancel_left]; exact he⟩
  choose d hd using hex
  have hscale (g : G) (x : R) (hx : x ∈ P ^ 1) : g • x - x * d g ∈ P ^ 2 := by
    obtain ⟨a, b, hb, rfl⟩ := Ideal.exists_mul_add_mem_pow_succ hP π x hπ hn hx
    have hc : g • π * (g • a - a) ∈ P ^ 2 := Ideal.mul_mem_mul
      (smul_mem_pow (hs g) hπ) (hI g a)
    rw [smul_add, smul_mul']
    convert (P ^ 2).sub_mem
      ((P ^ 2).add_mem ((P ^ 2).add_mem hc ((P ^ 2).mul_mem_right a (hd g)))
        (smul_mem_pow (hs g) hb)) ((P ^ 2).mul_mem_right (d g) hb) using 1
    ring
  have hinj {x y : R} (h : π * (x - y) ∈ P ^ 2) :
      Ideal.Quotient.mk P x = Ideal.Quotient.mk P y :=
    Ideal.Quotient.eq.mpr (Ideal.mem_prime_of_mul_mem_pow hP hn h)
  let χ : G →* R ⧸ P :=
    { toFun := fun g ↦ Ideal.Quotient.mk P (d g)
      map_one' := by
        rw [← map_one (Ideal.Quotient.mk P)]
        apply hinj
        simpa only [one_smul, neg_sub, mul_sub, mul_one] using (P ^ 2).neg_mem (hd 1)
      map_mul' := fun g h ↦ by
        rw [← map_mul]
        apply hinj
        convert (P ^ 2).sub_mem ((P ^ 2).add_mem (hscale g _ (smul_mem_pow (hs h) hπ))
          ((P ^ 2).mul_mem_right (d g) (hd h))) (hd (g * h)) using 1
        rw [mul_smul]
        ring }
  refine ⟨χ.toHomUnits, fun g ↦ ?_⟩
  rw [Units.ext_iff, Units.val_one, MonoidHom.coe_toHomUnits]
  change Ideal.Quotient.mk P (d g) = 1 ↔ _
  rw [← map_one (Ideal.Quotient.mk P)]
  constructor
  · intro h x hx
    have hx' : x ∈ P ^ 1 := by rwa [pow_one]
    have he : x * (d g - 1) ∈ P ^ 2 := Ideal.mul_mem_mul hx' (Ideal.Quotient.eq.mp h)
    simpa only [mul_sub, mul_one, sub_add_sub_cancel] using
      (P ^ 2).add_mem (hscale g x hx') he
  · intro h
    apply hinj
    convert (P ^ 2).sub_mem (h π (by simpa using hπ)) (hd g) using 1
    ring

end Nyll.NeukirchUchida.LocalShape

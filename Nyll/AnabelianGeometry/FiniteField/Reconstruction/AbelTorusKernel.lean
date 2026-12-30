/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelFrobeniusKernel
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.ReducedBoundaryKernel

/-!
# Recognition of the toric kernel from a pointed Abel diagram

The geometric criterion for Pic⁰ is used only on the target. The two
directions of the argument can have different finite fields of definition.
-/

public section

namespace AlgebraicCurve.Modulus

variable {K F L : Type} [Field K] [IsAlgClosed K] [Field F] [Field L]
  [Algebra K F] [Algebra K L] [IsCurveOver K F] [IsCurveOver K L]
  (m : Modulus K F) (n : Modulus K L)
  (g : SemilinearAut K F) (h : SemilinearAut K L)
  (p : Place K F) (hp : m p = 0) (hd : p.deg = 1)
  (t : Place K L) (ht : n t = 0) (he : t.deg = 1)

/-- An Abel correspondence intertwining split Frobenius takes the
kernel of the ordinary projection into the corresponding target kernel. -/
theorem toPic0_eq_zero_of_equivariant_abel
    (θ : m.ClassGroupZero ≃+ n.ClassGroupZero) {ι : Type*}
    (x : ι → Place K F) (y : ι → Place K L)
    (hx : ∀ v, m v = 0 → ∃ i, x i = v) (hy : ∀ i, n (y i) = 0)
    (hθ : ∀ i, θ (m.classAbel p hp hd (x i)) = n.classAbel t ht he (y i))
    (τ : ι → ι) (hτ : ∀ i, g • x i = x (τ i)) (hτ' : ∀ i, h • y i = y (τ i))
    (ht' : h • t = t)
    (k : Type) [Field k] [Fintype k] [Algebra k K] [Algebra.IsAlgebraic k K]
    (hg : ∀ a, SemilinearAut.baseAut g a = a ^ Fintype.card k)
    (hm : ∀ v, m v ≠ 0 → m v = 1) (hfix : ∀ v, m v ≠ 0 → g • v = v)
    (hvan : ∀ {A : Type} [AddCommGroup A] (f : A →+ Pic0 K L),
      (∀ a : A, ∃ r : ℕ+, IsUnit ((r : ℕ) : k) ∧ (r : ℕ) • a = 0) →
      (∀ r : ℕ+, Function.Surjective fun a : A => (r : ℕ) • a) →
      (∀ a, h • f a = Fintype.card k • f a) → f = 0)
    (z : m.ClassGroupZero) (hz : m.toPic0 z = 0) :
    n.toPic0 (θ z) = 0 := by
  let f := n.toPic0.comp (θ.toAddMonoidHom.comp m.toPic0.ker.subtype)
  have hzero : f = 0 := by
    apply hvan f (m.toPic0_ker_primeToTorsion hm k) (m.toPic0_ker_nsmul_surjective hm)
    intro a
    exact m.toPic0_frobenius_of_equivariant_abel n g h p hp hd t ht he θ x y hx hy hθ
      τ hτ hτ' ht' (Fintype.card k) hg hm hfix a.val a.property
  exact DFunLike.congr_fun hzero (⟨z, hz⟩ : m.toPic0.ker)

end AlgebraicCurve.Modulus

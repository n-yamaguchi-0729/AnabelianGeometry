/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.AlgebraicCurves.FunctionFields.Extensions.ProductPowers
public import Nyll.AlgebraicCurves.FunctionFields.Extensions.ProductEmbedding
public import Nyll.AlgebraicCurves.FunctionFields.Constants.BasisExtension
public import Mathlib.Data.Set.Card

/-! # Geometric conjugates of factors of mixed products -/

public section

namespace AlgebraicCurve

open scoped TensorProduct

variable {k A E X ι J : Type*} [Field k] [Field A] [Field E] [Field X]
    [Algebra k A] [Algebra k E] [Algebra k X] [Algebra E X] [IsScalarTower k E X]
    [IsAlgClosed k] [IsAlgClosed A] [IsAlgClosed E] [IsAlgClosed X]
    (f : A →ₐ[k] X) {x : J → A} (hx : IsTranscendenceBasis k x)
    (hi : AlgebraicIndependent E (f ∘ x)) (P : A → Prop)
    (s : Finset ι) (z : ι → X) (t : Finset k) (ht : 2 * s.card < t.card)
    (h : ∀ c ∈ t, ∃ d : ℕ, d ≠ 0 ∧ ∃ a : A, P a ∧ ∃ u : E,
      (∏ r ∈ s, (z r - f (algebraMap k A c))) ^ d = f a * algebraMap E X u)

include hx hi ht h

private theorem exists_tensor_lifts :
    (∀ r ∈ s, z r ∉ Set.range (algebraMap E X) → ∃ a : A, f a = z r) ∧
    ∃ y : ι → E ⊗[k] A, ∀ r ∈ s,
      (Algebra.TensorProduct.lift (Algebra.ofId E X) f
        (fun _ _ ↦ Commute.all _ _)) (y r) = z r := by
  let R := E ⊗[k] A
  let m : R →ₐ[E] X :=
    Algebra.TensorProduct.lift (Algebra.ofId E X) f (fun _ _ ↦ Commute.all _ _)
  let b := Module.Free.chooseBasis k A
  have he (a : k) : f (algebraMap k A a) = algebraMap E X (algebraMap k E a) :=
    (f.commutes a).trans (IsScalarTower.algebraMap_apply k E X a)
  have hb := linearIndependent_of_basisExtension f hx hi b.linearIndependent
  have hm (c : k) (hc : c ∈ t) : ∃ d : ℕ, d ≠ 0 ∧ ∃ (a : A) (u : E),
      (∏ r ∈ s, (z r - f (algebraMap k A c))) ^ d = f a * algebraMap E X u := by
    obtain ⟨d, hd, a, _, hu⟩ := h c hc
    exact ⟨d, hd, a, hu⟩
  have hh (r : ι) (hr : r ∈ s) (hz : z r ∉ Set.range (algebraMap E X)) :
      ∃ a : A, f a = z r :=
    range_of_mixed_products f.toRingHom (algebraMap E X) he b
      (by rw [toAlgebra_algebraMap]; exact hb) s z t ht hm hr hz
  have hy (r : ι) : ∃ y : R, r ∈ s → m y = z r := by
    by_cases hr : r ∈ s
    · by_cases hz : z r ∈ Set.range (algebraMap E X)
      · obtain ⟨c, hc⟩ := hz
        exact ⟨algebraMap E R c, fun _ ↦ (m.commutes c).trans hc⟩
      obtain ⟨a, ha⟩ := hh r hr hz
      refine ⟨(1 : E) ⊗ₜ[k] a, fun _ ↦ ?_⟩
      change algebraMap E X 1 * f a = z r
      rw [map_one, one_mul]
      exact ha
    exact ⟨0, fun h ↦ (hr h).elim⟩
  choose y hy using hy
  exact ⟨hh, y, hy⟩

/-- A nonconstant factor of a mixed product descends to the first
field. Every conjugate fixing the permitted multipliers and the
ground field also occurs as a factor. The bound counts indices,
so repeated roots and inseparable polynomials cause no issue. -/
theorem orbit_of_mixed_products {q : ι} (hq : q ∈ s)
    (hz : z q ∉ Set.range (algebraMap E X)) :
    ∃ a : A, f a = z q ∧ ∃ S : Set A, S.Finite ∧ S.ncard ≤ s.card ∧
      ∀ g : RingAut A, (∀ c : k, g (algebraMap k A c) = algebraMap k A c) →
        (∀ b, P b → g b = b) → g a ∈ S := by
  let R := E ⊗[k] A
  let m : R →ₐ[E] X :=
    Algebra.TensorProduct.lift (Algebra.ofId E X) f (fun _ _ ↦ Commute.all _ _)
  have hm : Function.Injective m := basisExtensionMulMap_injective f hx hi
  let i : A →ₐ[k] R := Algebra.TensorProduct.includeRight
  have hmi (a : A) : m (i a) = f a := by
    change algebraMap E X 1 * f a = f a
    rw [map_one, one_mul]
  obtain ⟨hh, y, hy⟩ := exists_tensor_lifts f hx hi P s z t ht h
  change ∀ r ∈ s, m (y r) = z r at hy
  obtain ⟨a, ha⟩ := hh q hq hz
  let T := z '' (s : Set ι)
  have hT : T.Finite := s.finite_toSet.image z
  refine ⟨a, ha, f ⁻¹' T, hT.preimage f.injective.injOn, ?_, ?_⟩
  · apply (Set.ncard_le_ncard_of_injOn f (fun _ h ↦ h) f.injective.injOn hT).trans
    simpa only [Set.ncard_coe_finset] using Set.ncard_image_le (f := z) s.finite_toSet
  intro g hg hp
  let G : A ≃ₐ[k] A := AlgEquiv.ofCommutes g hg
  let σ : R ≃ₐ[E] R := Algebra.TensorProduct.congr (AlgEquiv.refl : E ≃ₐ[E] E) G
  have hσ (v : A) : σ (i v) = i (g v) := rfl
  let j : k ↪ E := ⟨algebraMap k E, (algebraMap k E).injective⟩
  have hfix (u : E) (hu : u ∈ t.map j) : ∃ d : ℕ, d ≠ 0 ∧
      σ ((∏ r ∈ s, (y r - algebraMap E R u)) ^ d) =
        (∏ r ∈ s, (y r - algebraMap E R u)) ^ d := by
    obtain ⟨c, hc, rfl⟩ := Finset.mem_map.mp hu
    obtain ⟨d, hd, v, hv, w, hw⟩ := h c hc
    have hval : (∏ r ∈ s, (y r - algebraMap E R (j c))) ^ d = i v * algebraMap E R w := by
      apply hm
      rw [map_pow, map_prod, map_mul, hmi, m.commutes, ← hw]
      congr 1
      refine Finset.prod_congr rfl fun r hr ↦ ?_
      rw [map_sub, hy r hr, m.commutes, f.commutes]
      exact congrArg (z r - ·) (IsScalarTower.algebraMap_apply k E X c).symm
    exact ⟨d, hd, by rw [hval, map_mul, hσ, hp v hv, σ.commutes]⟩
  obtain ⟨r, hr, hr'⟩ := conjugate_of_product_powers m hm σ s y (t.map j)
    (by rwa [Finset.card_map]) hfix hq (by rwa [hy q hq])
  have hq' : y q = i a := hm ((hy q hq).trans ((hmi a).trans ha).symm)
  rw [hq', hσ] at hr'
  exact ⟨r, hr, (hy r hr).symm.trans ((congrArg m hr'.symm).trans (hmi _))⟩

end AlgebraicCurve

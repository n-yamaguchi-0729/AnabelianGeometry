/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Order.Filter.FilterProduct
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.RingTheory.AlgebraicIndependent.Defs
public import Mathlib.Algebra.Ring.Pi

/-! # Algebraic independence over coefficient germs -/

public section

namespace Filter.Germ

open MvPolynomial

variable {ι k T σ : Type*} [Field k] [Field T] (l : Filter ι) (e : ι → k →+* T)

/-- Pointwise homomorphisms induce a homomorphism between the
corresponding rings of germs, allowing the maps to vary. -/
@[expose] def familyMap : Germ l k →+* Germ l T where
  toFun := map' (fun f i ↦ e i (f i))
    (fun _ _ h ↦ h.mono fun i h' ↦ congrArg (e i) h')
  map_zero' := coe_eq.mpr (Eventually.of_forall fun i ↦ map_zero (e i))
  map_one' := coe_eq.mpr (Eventually.of_forall fun i ↦ map_one (e i))
  map_add' f g := by
    refine inductionOn₂ f g fun a b ↦ ?_
    exact coe_eq.mpr (Eventually.of_forall fun i ↦ map_add (e i) (a i) (b i))
  map_mul' f g := by
    refine inductionOn₂ f g fun a b ↦ ?_
    exact coe_eq.mpr (Eventually.of_forall fun i ↦ map_mul (e i) (a i) (b i))

variable (y : σ → ι → T)

/-- Evaluation with germs as coefficients is represented by
evaluation with each coordinate of the coefficients. -/
theorem eval₂Hom_family (f : MvPolynomial σ (ι → k)) :
    eval₂Hom (familyMap l e) (fun j ↦ ofFun (y j)) (MvPolynomial.map (coeRingHom l) f) =
      ofFun (fun i ↦ eval₂Hom (e i) (fun j ↦ y j i)
        (MvPolynomial.map (Pi.evalRingHom (fun _ ↦ k) i) f)) := by
  induction f using MvPolynomial.induction_on with
  | C a =>
    simp only [map_C, eval₂Hom_C]
    rfl
  | add f g hf hg =>
    simp only [map_add, hf, hg]
    rfl
  | mul_X f j hf =>
    simp only [map_mul, map_X, eval₂Hom_X', hf]
    rfl

/-- If every bounded degree in one specified variable eventually
rules out nonzero relations with arbitrary coefficients, then the
germs are algebraically independent over the full coefficient germs. -/
theorem algebraicIndependent_of_degree (j : σ)
    (h : ∀ m : ℕ, ∀ᶠ i in l, ∀ f : MvPolynomial σ k, f.degreeOf j ≤ m →
      eval₂Hom (e i) (fun s ↦ y s i) f = 0 → f = 0) :
    let _ := (familyMap l e).toAlgebra
    AlgebraicIndependent (Germ l k) (fun s ↦ (ofFun (y s) : Germ l T)) := by
  intro alg
  apply algebraicIndependent_iff.mpr
  intro f hf
  have hs : Function.Surjective (coeRingHom l : (ι → k) →+* Germ l k) :=
    fun a ↦ inductionOn a fun b ↦ ⟨b, rfl⟩
  obtain ⟨p, rfl⟩ := MvPolynomial.map_surjective _ hs f
  let π (i : ι) := Pi.evalRingHom (fun _ ↦ k) i
  have hz : ∀ᶠ i in l, eval₂Hom (e i) (fun s ↦ y s i) (MvPolynomial.map (π i) p) = 0 :=
    coe_eq.mp ((eval₂Hom_family l e y p).symm.trans hf)
  apply MvPolynomial.ext
  intro a
  rw [coeff_map]
  change (coeRingHom l) (p.coeff a) = 0
  apply coe_eq.mpr
  filter_upwards [hz, h (p.degreeOf j)] with i hi hi'
  have hd : (MvPolynomial.map (π i) p).degreeOf j ≤ p.degreeOf j := by
    rw [degreeOf_eq_sup, degreeOf_eq_sup]
    exact Finset.sup_mono (support_map_subset ..)
  change π i (p.coeff a) = 0
  rw [← coeff_map, hi' _ hd hi]
  rfl

end Filter.Germ

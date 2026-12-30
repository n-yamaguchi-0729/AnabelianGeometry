/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.AlgebraicCurves.FiniteFields.TwistedOpenPoints
import Nyll.AlgebraicCurves.Models.Construction.NormalCurve
import StacksFrontier.AlgebraicGeometry.Descent.EtaleLocal.Normal
import Mathlib.RingTheory.Ideal.GoingUp

/-! # Invariant closed points of normal affine curves over finite fields -/

public section

universe u

open CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.WeilBound Stacks.EtaleCohomology Stacks.Drinfeld

namespace AlgebraicCurve

variable {k R : Type u} [Field k] [CommRing R] [Algebra k R]

private theorem specMap_pow (σ : R ≃ₐ[k] R) (n : ℕ) :
    compPow (Spec.map (CommRingCat.ofHom σ.toRingHom)) n =
      Spec.map (CommRingCat.ofHom (σ ^ n).toRingHom) := by
  induction n with
  | zero =>
    rw [pow_zero, compPow]
    exact (Scheme.Spec.map_id _).symm
  | succ n ih =>
    rw [compPow, ih, ← Spec.map_comp, pow_succ']
    rfl

/-- Every nonempty basic open in a normal affine curve over a finite field contains
a closed point invariant under the given finite-order automorphism. The constant
field of the curve need not equal the chosen ground field. -/
theorem exists_invariant_maximal_ideal [Finite k] [IsDomain R] [IsIntegrallyClosed R]
    [Algebra.FiniteType k R] (hd : ringKrullDim R = 1)
    (σ : R ≃ₐ[k] R) {n : ℕ} (hn : 0 < n) (hσ : σ ^ n = 1) {r : R} (hr : r ≠ 0) :
    ∃ I : Ideal R, I.IsMaximal ∧ r ∉ I ∧ ∀ a, σ a ∈ I ↔ a ∈ I := by
  let : Fintype k := Fintype.ofFinite k
  obtain ⟨p, hp⟩ := CharP.exists k
  have : Fact p.Prime := ⟨CharP.char_is_prime k p⟩
  obtain ⟨e, -, he⟩ := FiniteField.card k p
  let X := Spec (.of R)
  let f := Spec.map (CommRingCat.ofHom (algebraMap k R))
  have : IsNormal X := isNormal_spec_of_isNormalRing (IsNormalRing.of_isIntegrallyClosed R)
  have : LocallyOfFiniteType f := (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mpr
    (RingHom.finiteType_algebraMap.mpr inferInstance)
  have : SmoothOfRelativeDimension 1 f := smooth_curve_of_normal f
    ((PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim R).trans hd)
  let s : X ≅ X := Scheme.Spec.mapIso σ.toRingEquiv.toCommRingCatIso.op
  have hs : s.hom ≫ f = f := by
    change Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ Spec.map _ = _
    rw [← Spec.map_comp]
    exact congrArg (fun g : k →+* R ↦ Spec.map (CommRingCat.ofHom g)) (RingHom.ext σ.commutes)
  have hs' : compPow s.hom n = 𝟙 X := by
    change compPow (Spec.map (CommRingCat.ofHom σ.toRingHom)) n = _
    rw [specMap_pow, hσ]
    exact Scheme.Spec.map_id _
  let U : X.Opens := PrimeSpectrum.basicOpen r
  have hu : (U : Set X).Nonempty :=
    ⟨(⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum R), hr⟩
  obtain ⟨Ω, _, _, _, _, d, -, z, hz, hb, ht⟩ :=
    exists_twisted_point_avoiding f p e he s hs hn hs' U hu
  let b : R →+* Ω := (Spec.preimage z).hom
  have hb' : Spec.map (CommRingCat.ofHom b) = z := Spec.map_preimage z
  let _ : Algebra R Ω := b.toAlgebra
  have : IsScalarTower k R Ω := IsScalarTower.of_algebraMap_eq fun a ↦ by
    have h : Spec.map (CommRingCat.ofHom (algebraMap k R) ≫ CommRingCat.ofHom b) =
        Spec.map (CommRingCat.ofHom (algebraMap k Ω)) := by
      rw [Spec.map_comp, hb']
      exact hb
    exact (ConcreteCategory.congr_hom (Spec.map_injective h) a).symm
  have hi : b.IsIntegral := fun x ↦ show _root_.IsIntegral R x from
    (Algebra.IsIntegral.isIntegral (R := k) x).tower_top
  let x : PrimeSpectrum Ω := ⟨⊥, Ideal.isPrime_bot⟩
  refine ⟨(⊥ : Ideal Ω).comap b,
    Ideal.isMaximal_comap_of_isIntegral_of_isMaximal b hi ⊥, ?_, ?_⟩
  · have h := hz (Set.mem_range_self x)
    rw [← hb'] at h
    exact h
  · let a := Spec.map (CommRingCat.ofHom (iterateFrobenius Ω p (e * d)))
    have hx : s.hom (z x) = z x := by
      have he : s.hom (z x) = z (a x) :=
        congrArg (fun g : Spec (.of Ω) ⟶ X ↦ g x) ht
      exact he.trans (congrArg z (Subsingleton.elim (a x) x))
    rw [← hb'] at hx
    exact fun y ↦ SetLike.ext_iff.mp (congrArg PrimeSpectrum.asIdeal hx) y

end AlgebraicCurve

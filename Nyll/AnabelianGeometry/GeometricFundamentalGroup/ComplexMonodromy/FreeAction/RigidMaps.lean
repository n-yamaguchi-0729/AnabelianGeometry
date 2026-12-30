/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.RingTheory.Filtration
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.Localization.Submodule
public import Mathlib.RingTheory.Unramified.Basic

/-!
# Rigidity of algebra maps at an unramified point

Maps from a formally unramified algebra into a Noetherian domain
coincide if they agree after taking one residue. For a localization of
the source, first localize the target at the common point so that the
maps extend. Injectivity into the local domain gives equality before
localization.
-/

@[expose] public section

namespace AnabelianGeometry.GeometricFundamentalGroup.ComplexMonodromy

variable {R A B : Type*} [CommRing R] [CommRing A] [CommRing B]
  [Algebra R A] [Algebra R B]

/-- Agreement at one point forces equality for maps from a formally
unramified algebra into a Noetherian domain. -/
theorem eq_of_point_eq_of_formallyUnramified [IsDomain B] [IsNoetherianRing B]
    [Algebra.FormallyUnramified R A]
    {D : Type*} [Ring D] [Nontrivial D] (p : B →+* D)
    {σ τ : A →ₐ[R] B} (h : ∀ a, p (σ a) = p (τ a)) : σ = τ := by
  apply Algebra.FormallyUnramified.ext_of_iInf p.ker
    (p.ker.iInf_pow_eq_bot_of_isDomain p.ker_ne_top)
  intro a
  rw [Ideal.Quotient.eq, RingHom.mem_ker, map_sub, h, sub_self]

variable {F : Type*} [Field F]

private theorem exists_lift_at_point (M : Submonoid A)
    (C : Type*) [CommRing C] [Algebra R C] [Algebra A C] [IsScalarTower R A C]
    [IsLocalization M C] (p : B →+* F) [p.ker.IsPrime] (σ : A →ₐ[R] B)
    (hM : ∀ m : M, p (σ m.val) ≠ 0) :
    ∃ e : C →ₐ[R] Localization.AtPrime p.ker, ∀ a : A,
      e (algebraMap A C a) = algebraMap B (Localization.AtPrime p.ker) (σ a) := by
  let T := Localization.AtPrime p.ker
  let φ := (IsScalarTower.toAlgHom R B T).comp σ
  have hu (m : M) : IsUnit (φ m.val) :=
    (IsLocalization.AtPrime.isUnit_to_map_iff T p.ker (σ m.val)).mpr (hM m)
  refine ⟨IsLocalization.liftAlgHom (f := φ) hu, fun a => ?_⟩
  exact IsLocalization.lift_eq (S := C) (g := φ.toRingHom) hu a

/-- If the source becomes formally unramified after localization, it is
enough that the common point avoids all inverted elements. The two maps
need not preserve the multiplicative set. -/
theorem eq_of_point_eq_of_formallyUnramified_localization [IsDomain B] [IsNoetherianRing B]
    (M : Submonoid A)
    (C : Type*) [CommRing C] [Algebra R C] [Algebra A C] [IsScalarTower R A C]
    [IsLocalization M C] [Algebra.FormallyUnramified R C] (p : B →+* F)
    {σ τ : A →ₐ[R] B} (hM : ∀ m : M, p (σ m.val) ≠ 0)
    (h : ∀ a, p (σ a) = p (τ a)) : σ = τ := by
  have := p.ker_isPrime
  let T := Localization.AtPrime p.ker
  obtain ⟨s, hs⟩ := exists_lift_at_point M C p σ hM
  obtain ⟨t, ht⟩ := exists_lift_at_point M C p τ (fun m => (h m.val) ▸ hM m)
  have hu (x : p.ker.primeCompl) : IsUnit (p x.val) := isUnit_iff_ne_zero.mpr x.property
  let q : T →+* F := IsLocalization.lift (g := p) hu
  have hq (x : B) : q (algebraMap B T x) = p x := IsLocalization.lift_eq hu x
  have he : q.comp s.toRingHom = q.comp t.toRingHom := by
    apply IsLocalization.ringHom_ext M
    apply RingHom.ext
    intro a
    change q (s (algebraMap A C a)) = q (t (algebraMap A C a))
    rw [hs, ht, hq, hq, h]
  have hst : s = t := eq_of_point_eq_of_formallyUnramified q (fun c => DFunLike.congr_fun he c)
  apply AlgHom.ext
  intro a
  apply IsLocalization.injective T p.ker.primeCompl_le_nonZeroDivisors
  rw [← hs, ← ht, hst]

end AnabelianGeometry.GeometricFundamentalGroup.ComplexMonodromy

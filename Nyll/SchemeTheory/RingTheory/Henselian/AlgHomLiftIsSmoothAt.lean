/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.RingTheory.Smooth.Locus
public import StacksFrontier.RingTheory.Etale.LiftSmoothMap
public import Nyll.SchemeTheory.RingTheory.Henselian.AlgHomLiftEtale
import StacksFrontier.RingTheory.Henselian.Pair.Lifting.Algebra

/-! # Lifting smooth points over henselian local rings -/

@[expose] public section

open IsLocalRing

universe u v

/-- A residue field point in the smooth locus lifts over a henselian local ring. -/
theorem HenselianLocalRing.exists_algHom_lift_of_isSmoothAt
    {R : Type u} [CommRing R] [HenselianLocalRing R]
    (S : Type v) [CommRing S] [Algebra R S] [Algebra.FinitePresentation R S]
    (φ : S →ₐ[R] ResidueField R)
    [(RingHom.ker φ.toRingHom).IsPrime] [Algebra.IsSmoothAt R (RingHom.ker φ.toRingHom)] :
    ∃ ψ : S →ₐ[R] R, ∀ s, algebraMap R (ResidueField R) (ψ s) = φ s := by
  obtain ⟨f, hf, hsmooth⟩ := Algebra.IsSmoothAt.exists_notMem_smooth R (RingHom.ker φ.toRingHom)
  let : Algebra.Smooth R (Localization.Away f) := hsmooth
  have hunit : ∀ y : Submonoid.powers f, IsUnit (φ y) := by
    rintro ⟨y, n, rfl⟩
    rw [map_pow]
    exact (isUnit_iff_ne_zero.mpr fun h => hf (RingHom.mem_ker.mpr h)).pow n
  let φf : Localization.Away f →ₐ[R] ResidueField R :=
    IsLocalization.liftAlgHom (M := Submonoid.powers f) hunit
  let j : S →ₐ[R] Localization.Away f := IsScalarTower.toAlgHom R S (Localization.Away f)
  obtain ⟨ψ, hψ⟩ := exists_lift_of_smooth_of_henselianPair (R := R)
    (maximalIdeal R) (henselianPair_of_henselianRing R (maximalIdeal R)) φf
  refine ⟨ψ.comp j, fun s ↦ ?_⟩
  change (Ideal.Quotient.mk (maximalIdeal R)) (ψ (j s)) = φ s
  exact (DFunLike.congr_fun hψ (j s)).trans (IsLocalization.lift_eq hunit s)

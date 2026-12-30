/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.RingTheory.DiscreteValuationRing.TFAE

public import Nyll.SchemeTheory.FiniteEtale.Algebra.IntegralPointResidue
public import Nyll.SchemeTheory.GroupSchemes.HopfAlgebra.IntegralPoints
public import Nyll.SchemeTheory.GroupSchemes.HopfAlgebra.DVRReductionKernel
public import Mathlib.RingTheory.Bialgebra.Hom

/-! # Ramification bounds after restricting geometric torsion points -/

@[expose] public section

open WithConv

namespace HopfAlgebra

universe u v w

variable {R A B S : Type u} {K : Type v} {L : Type w}
variable [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
variable [CommRing S] [IsIntegrallyClosed S] [IsLocalRing S]
variable [CommRing A] [HopfAlgebra R A] [Algebra.IsIntegral R A]
variable [CommRing B] [HopfAlgebra R B] [Algebra.IsIntegral R B]
variable [Field K] [Algebra R K] [IsFractionRing R K]
variable [Field L] [Algebra S L] [IsFractionRing S L] [Algebra R S] [Algebra R L]
variable [IsScalarTower R S L]

/-- Extending the coefficient field preserves multiplication of group points. -/
def pointMapCoefficients (k : K →ₐ[R] L) :
    WithConv (B →ₐ[R] K) →* WithConv (B →ₐ[R] L) where
  toFun y := toConv (k.comp y.ofConv)
  map_one' := by
    apply WithConv.ofConv_injective
    apply AlgHom.ext
    intro b
    simp only [AlgHom.comp_apply, AlgHom.convOne_apply, AlgHom.commutes]
  map_mul' y z := WithConv.ofConv_injective (AlgHom.comp_convMul_distrib k y z)

/-- Restriction along a bialgebra map preserves multiplication of group points. -/
def pointRestrict (q : B →ₐc[R] A) :
    WithConv (A →ₐ[R] L) →* WithConv (B →ₐ[R] L) where
  toFun x := toConv (x.ofConv.comp q)
  map_one' := by
    apply WithConv.ofConv_injective
    apply AlgHom.ext
    intro b
    simp only [AlgHom.comp_apply, AlgHom.convOne_apply]
    exact congrArg (algebraMap R L) (DFunLike.congr_fun q.counitAlgHom_comp b)
  map_mul' x y := WithConv.ofConv_injective (AlgHom.convMul_comp_bialgHom_distrib x y q)

/-- The rational restriction of a geometric torsion point that reduces to the
identity has order bounded by the ramification valuation of the original DVR. -/
theorem rationalRestriction_pow_ramification_eq_one
    (p : ℕ) (hp0 : (p : R) ≠ 0) (hp : (p : R) ∈ IsLocalRing.maximalIdeal R)
    (j : R →ₐ[R] S) [IsLocalHom j.toRingHom] (k : K →ₐ[R] L)
    (hjk : ∀ r : R, algebraMap S L (j r) = k (algebraMap R K r))
    (q : B →ₐc[R] A) (x : WithConv (A →ₐ[R] L)) (y : WithConv (B →ₐ[R] K))
    (hxy : k.comp y.ofConv = x.ofConv.comp q)
    (hx : ∀ a : A, IsLocalRing.residue S (SchemeTheory.integralPointLift R S L A x.ofConv a) =
      IsLocalRing.residue S (j (Bialgebra.counitAlgHom R A a)))
    {n : ℕ} (hn : x ^ (p ^ n) = 1) :
    y ^ (p ^ (IsDiscreteValuationRing.addVal R (p : R)).toNat) = 1 := by
  let s := pointMapCoefficients (B := B) k
  let r := pointRestrict (L := L) q
  have hsr : s y = r x := congrArg toConv hxy
  have hsi : Function.Injective s := by
    intro a b hab
    apply WithConv.ofConv_injective
    apply AlgHom.ext
    intro z
    apply k.injective
    exact congrArg (fun a : WithConv (B →ₐ[R] L) ↦ a z) hab
  have hy : y ^ (p ^ n) = 1 := by
    apply hsi
    rw [map_pow, hsr, ← map_pow, hn, map_one, map_one]
  let E := SchemeTheory.integralConvolutionPointEquiv R B K
  let yR := E.symm y
  have ht : yR ^ (p ^ n) = 1 := by
    apply E.injective
    rw [map_pow, E.apply_symm_apply, hy, map_one]
  have hRed (b : B) (hb : b ∈ RingHom.ker (Bialgebra.counitAlgHom R B).toRingHom) :
      yR b ∈ IsLocalRing.maximalIdeal R := by
    apply (IsLocalRing.residue_eq_zero_iff _).mp
    have hr := SchemeTheory.integralPointLift_residue_eq_of_comp j k hjk
      (q : B →ₐ[R] A) x.ofConv y.ofConv hxy (Bialgebra.counitAlgHom R A) hx b
    change IsLocalRing.residue R (yR b) =
      IsLocalRing.residue R (Bialgebra.counitAlgHom R A (q b)) at hr
    rw [show Bialgebra.counitAlgHom R A (q b) = Bialgebra.counitAlgHom R B b from
      DFunLike.congr_fun q.counitAlgHom_comp b] at hr
    rw [show Bialgebra.counitAlgHom R B b = 0 from hb, map_zero] at hr
    exact hr
  have hbound := pow_ramification_eq_one_of_trivial_reduction p hp0 hp hRed ⟨n, ht⟩
  have heq := congrArg E hbound
  change E ((E.symm y) ^ (p ^ (IsDiscreteValuationRing.addVal R (p : R)).toNat)) = E 1 at heq
  rwa [map_pow, E.apply_symm_apply, map_one] at heq

end HopfAlgebra

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.GroupSchemes.HopfAlgebra.FractionHopfSubalgebra
public import Nyll.SchemeTheory.GroupSchemes.HopfAlgebra.InvariantConstantCharacter
public import Nyll.SchemeTheory.GroupSchemes.HopfAlgebra.RationalRestrictionReduction

/-! # Uniform bounds on reductions of finite constant characters -/

@[expose] public section

open scoped TensorProduct nonZeroDivisors FiniteGroupFunctions
open WithConv

namespace HopfAlgebra

universe u v

variable {R A S K L : Type u} {G : Type v}
variable [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
variable [CommRing A] [HopfAlgebra R A] [Module.Finite R A] [Module.Flat R A]
variable [Field K] [Algebra R K] [IsFractionRing R K]
variable [Field L] [Algebra K L] [Algebra R L] [IsScalarTower R K L]
variable [IsSepClosed L] [IsGalois K L] [Algebra.Etale K (K ⊗[R] A)]
variable [CommRing S] [IsIntegrallyClosed S] [IsLocalRing S] [Algebra R S]
variable [Algebra S L] [IsFractionRing S L] [IsScalarTower R S L]
variable [Finite G] [Group G]

local notation "Aₖ" => K ⊗[R] A
local notation "T" => WithConv (Aₖ →ₐ[K] L)

/-- A constant-valued Galois-invariant character at any finite level has uniformly
bounded image on the kernel of reduction, independently of the torsion level. -/
theorem pow_ramification_eq_one_for_invariant_constantCharacter
    (p : ℕ) (hp0 : (p : R) ≠ 0) (hp : (p : R) ∈ IsLocalRing.maximalIdeal R)
    (j : R →ₐ[R] S) [IsLocalHom j.toRingHom]
    (hjk : ∀ r : R, algebraMap S L (j r) = algebraMap R L r)
    (χ : T →* G) (hχ : ∀ (σ : L ≃ₐ[K] L) (x : Aₖ →ₐ[K] L),
      χ (toConv (σ.toAlgHom.comp x)) = χ (toConv x))
    (x : WithConv (A →ₐ[R] L))
    (hx : ∀ a : A, IsLocalRing.residue S (SchemeTheory.integralPointLift R S L A x.ofConv a) =
      IsLocalRing.residue S (j (Bialgebra.counitAlgHom R A a)))
    {n : ℕ} (hn : x ^ (p ^ n) = 1) :
    χ ((scalarExtensionPointsEquiv R K A L).symm x) ^
      (p ^ (IsDiscreteValuationRing.addVal R (p : R)).toNat) = 1 := by
  classical
  let : Fintype G := Fintype.ofFinite G
  obtain ⟨g, hg⟩ := SchemeTheory.InvariantPointDescent.exists_bialgebraPullback_of_invariant χ hχ
  let C := (g : (G → K) →ₐ[K] Aₖ).range
  let B := fractionLattice C
  obtain ⟨hB, q, _, hq⟩ := exists_fractionLattice_hopfAlgebra (R := R) g
  let : HopfAlgebra R B := hB
  let : Algebra R B := hB.toBialgebra.toAlgebra
  let qₐ := (q : B →ₐ[R] A)
  have hq_val (b : B) : qₐ b = b.val := hq b
  have hq_injective : Function.Injective qₐ := by
    intro a b hab
    exact Subtype.ext ((hq_val a).symm.trans (hab.trans (hq_val b)))
  let : Module.Finite R B := Module.Finite.of_injective qₐ.toLinearMap hq_injective
  let E := scalarExtensionPointsEquiv R K A L
  let xK := E.symm x
  let k := IsScalarTower.toAlgHom R K L
  let u := x.ofConv.comp qₐ
  have huR (b : B) : u b ∈ k.range := by
    have hb : (1 ⊗ₜ[R] b.val : Aₖ) ∈ C := b.property
    obtain ⟨c, hc⟩ := hb
    refine ⟨c (χ xK), ?_⟩
    change algebraMap K L (c (χ xK)) = x (qₐ b)
    calc
      _ = xK ((g : (G → K) →ₐ[K] Aₖ) c) := (hg c xK).symm
      _ = xK (1 ⊗ₜ[R] b.val) := congrArg (fun z : Aₖ ↦ xK z) hc
      _ = E xK b.val := (scalarExtensionPointsEquiv_apply R K A L xK b.val).symm
      _ = x b.val := congrArg (fun z : WithConv (A →ₐ[R] L) ↦ z b.val) (E.apply_symm_apply x)
      _ = x (qₐ b) := congrArg (fun z : A ↦ x z) (hq_val b).symm
  let ek := AlgEquiv.ofInjective k k.injective
  let y := toConv (ek.symm.toAlgHom.comp (u.codRestrict k.range huR))
  have hyx : k.comp y.ofConv = u := by
    apply AlgHom.ext
    intro b
    change ((ek (ek.symm (u.codRestrict k.range huR b)) : k.range) : L) = u b
    exact congrArg Subtype.val (ek.apply_symm_apply (u.codRestrict k.range huR b))
  have hy := rationalRestriction_pow_ramification_eq_one p hp0 hp j k
    (fun r ↦ (hjk r).trans ((k.commutes r).symm)) q x y hyx hx hn
  let m := p ^ (IsDiscreteValuationRing.addVal R (p : R)).toNat
  have hqx : pointMapCoefficients (B := B) k y = pointRestrict (L := L) q x := congrArg toConv hyx
  have hqpow : pointRestrict (L := L) q (x ^ m) = 1 := by
    rw [map_pow, ← hqx, ← map_pow, hy, map_one]
  have hqEval (b : B) : (x ^ m) b.val = (1 : WithConv (A →ₐ[R] L)) b.val := by
    have hz := congrArg (fun t : WithConv (B →ₐ[R] L) ↦ t b) hqpow
    change (x ^ m) (qₐ b) = (1 : WithConv (B →ₐ[R] L)) b at hz
    have hC : Coalgebra.counit (R := R) (qₐ b) = Coalgebra.counit (R := R) b :=
      DFunLike.congr_fun q.counitAlgHom_comp b
    rw [AlgHom.convOne_apply, ← hC, hq_val] at hz
    rw [AlgHom.convOne_apply]
    exact hz
  have hEval (c : G → K) : (xK ^ m) (g c) = (1 : T) (g c) := by
    obtain ⟨⟨a, s⟩, ha⟩ := IsLocalizedModule.surj R⁰ (TensorProduct.mk R K A 1) (g c)
    change (s : R) • (g c : Aₖ) = 1 ⊗ₜ[R] a at ha
    have haB : a ∈ B := by
      change (1 ⊗ₜ[R] a : Aₖ) ∈ C
      rw [← ha, ← algebraMap_smul K (s : R)]
      exact C.toSubmodule.smul_mem (algebraMap R K (s : R))
        (show g c ∈ C from ⟨c, rfl⟩)
    have hpow : E (xK ^ m) = x ^ m := by rw [map_pow, E.apply_symm_apply]
    have hOne : E (1 : T) = 1 := map_one E
    have hav : (xK ^ m) (1 ⊗ₜ[R] a) = (1 : T) (1 ⊗ₜ[R] a) := by
      calc
        _ = E (xK ^ m) a := (scalarExtensionPointsEquiv_apply R K A L (xK ^ m) a).symm
        _ = E (1 : T) a := by
          rw [hpow, hOne]
          exact hqEval ⟨a, haB⟩
        _ = _ := scalarExtensionPointsEquiv_apply R K A L 1 a
    rw [← ha, ← algebraMap_smul K (s : R)] at hav
    change (xK ^ m).ofConv ((algebraMap R K (s : R)) • g c) =
      (1 : T).ofConv ((algebraMap R K (s : R)) • g c) at hav
    rw [map_smul, map_smul, Algebra.smul_def, Algebra.smul_def] at hav
    have hs0 : algebraMap K L (algebraMap R K (s : R)) ≠ 0 := by
      simpa only [map_zero] using (algebraMap K L).injective.ne
        ((IsFractionRing.injective R K).ne (nonZeroDivisors.coe_ne_zero s))
    exact mul_left_cancel₀ hs0 hav
  change χ xK ^ m = 1
  rw [← map_pow]
  by_contra hne
  let c : G → K := fun a ↦ if a = χ (xK ^ m) then 1 else 0
  have hv := hEval c
  change (xK ^ m) ((g : (G → K) →ₐ[K] Aₖ) c) = (1 : T) ((g : (G → K) →ₐ[K] Aₖ) c) at hv
  rw [hg, hg, map_one] at hv
  have hc := (algebraMap K L).injective hv
  change (if χ (xK ^ m) = χ (xK ^ m) then (1 : K) else 0) =
    (if (1 : G) = χ (xK ^ m) then 1 else 0) at hc
  rw [ite_eq_left rfl, ite_eq_right (Ne.symm hne)] at hc
  exact one_ne_zero hc

end HopfAlgebra

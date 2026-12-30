/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.RingTheory.RingHom.StandardSmooth
public import Mathlib.RingTheory.Smooth.Locus
public import Nyll.SchemeTheory.RingTheory.GenericFiber.UnramifiedEmbedding
public import Nyll.SchemeTheory.RingTheory.Henselian.AlgHomLiftEtale
public import Nyll.ValuedFieldTheory.LocalField.DiscreteValuationField.PadicResidueIndependence

/-! # Injective p-adic lifts of smooth prime-field points -/

public section

noncomputable section

open scoped TensorProduct
open IsLocalRing Function

namespace PadicInt

variable (p : ℕ) [Fact p.Prime]

/-- The Henselian lift of a residue point along an étale morphism retains the
given coordinate map on the base ring. -/
theorem exists_padicLift_of_etale
    {B A : Type*} [CommRing B] [CommRing A] (g : B →+* A) (hg : g.Etale)
    (b : B →+* ℤ_[p]) (s : A →+* ZMod p) (h : toZMod.comp b = s.comp g) :
    ∃ f : A →+* ℤ_[p], f.comp g = b ∧ toZMod.comp f = s := by
  let _ : Algebra B A := g.toAlgebra
  let _ : Algebra.Etale B A := RingHom.etale_algebraMap.mp hg
  let _ : Algebra B ℤ_[p] := b.toAlgebra
  let K := ResidueField ℤ_[p]
  let _ : Algebra B K := ((residue ℤ_[p]).comp b).toAlgebra
  let _ : IsScalarTower B ℤ_[p] K := IsScalarTower.of_algebraMap_eq' rfl
  let E := ℤ_[p] ⊗[B] A
  let _ : Algebra.Etale ℤ_[p] E := Algebra.Etale.baseChange B A ℤ_[p]
  have hRes (x : ℤ_[p]) : PadicInt.residueField (residue ℤ_[p] x) = toZMod x := rfl
  let τ : A →ₐ[B] K :=
    { toRingHom := PadicInt.residueField.symm.toRingHom.comp s
      commutes' := fun r => by
        apply PadicInt.residueField.injective
        change PadicInt.residueField (PadicInt.residueField.symm (s (g r))) =
          PadicInt.residueField (residue ℤ_[p] (b r))
        rw [RingEquiv.apply_symm_apply, hRes]
        exact (RingHom.congr_fun h r).symm }
  let ψ := (AlgHom.liftEquiv B ℤ_[p] A K) τ
  let _ : HenselianLocalRing ℤ_[p] :=
    { is_henselian := fun f hf a ha hder =>
        HenselianRing.is_henselian f hf a ha (hder.map (Ideal.Quotient.mk _)) }
  obtain ⟨φ, hφ⟩ := HenselianLocalRing.exists_algHom_lift_of_etale E ψ
  let f := φ.toRingHom.comp (Algebra.TensorProduct.includeRight (R := B) (A := ℤ_[p])).toRingHom
  have hfg : f.comp g = b := by
    apply RingHom.ext
    intro z
    have hIncl : (Algebra.TensorProduct.includeRight (R := B) (A := ℤ_[p]) (B := A))
        (g z) = algebraMap B E z := (Algebra.TensorProduct.includeRight (R := B)
          (A := ℤ_[p]) (B := A)).commutes z
    change φ (Algebra.TensorProduct.includeRight (R := B) (g z)) = b z
    rw [hIncl]
    exact (φ.restrictScalars B).commutes z
  have hf : toZMod.comp f = s := by
    apply RingHom.ext
    intro z
    change toZMod (f z) = s z
    rw [← hRes]
    have hl := hφ (1 ⊗ₜ[B] z)
    change residue ℤ_[p] (f z) = ψ (1 ⊗ₜ[B] z) at hl
    rw [hl, AlgHom.liftEquiv_tmul, one_smul]
    exact PadicInt.residueField.apply_symm_apply (s z)
  exact ⟨f, hfg, hf⟩

/-- A chosen prime-field point of a smooth integral model has a p-adic lift
whose image lies on the generic fibre. -/
theorem exists_injective_padicLift_of_smooth
    {A : Type*} [CommRing A] [IsDomain A] [Algebra.Smooth ℤ A]
    (s : A →+* ZMod p) :
    ∃ f : A →+* ℤ_[p], Function.Injective f ∧ toZMod.comp f = s := by
  let m := RingHom.ker s
  have _ : m.IsPrime := RingHom.ker_isPrime s
  obtain ⟨d, hd, hS⟩ := Algebra.IsSmoothAt.exists_notMem_isStandardSmooth ℤ m
  let S := Localization.Away d
  let _ : Algebra.IsStandardSmooth ℤ S := hS
  have hd₀ : d ≠ 0 := fun hz => hd (hz ▸ Ideal.zero_mem _)
  let _ : IsDomain S :=
    IsLocalization.isDomain_localization (powers_le_nonZeroDivisors_of_noZeroDivisors hd₀)
  have hu : IsUnit (s d) := isUnit_iff_ne_zero.mpr hd
  let sS : S →+* ZMod p := IsLocalization.Away.lift d hu
  obtain ⟨n, g, _, hg⟩ := (RingHom.isStandardSmooth_algebraMap.mpr hS).exists_etale_mvPolynomial
  let B := MvPolynomial (Fin n) ℤ
  let a (i : Fin n) := sS (g (MvPolynomial.X i))
  obtain ⟨x, hx, hInd⟩ := exists_algebraicIndependent_lifts p n a
  let b : B →+* ℤ_[p] := (MvPolynomial.aeval x).toRingHom
  have hb : toZMod.comp b = sS.comp g := by
    apply MvPolynomial.ringHom_ext
    · intro z
      exact RingHom.congr_fun
        (Subsingleton.elim ((toZMod.comp b).comp MvPolynomial.C)
          ((sS.comp g).comp MvPolynomial.C)) z
    · intro i
      change toZMod ((MvPolynomial.aeval x) (MvPolynomial.X i)) = a i
      rw [MvPolynomial.aeval_X]
      exact hx i
  obtain ⟨f, hfg, hf⟩ := exists_padicLift_of_etale p g hg b sS hb
  let ι : ℤ_[p] →+* ℚ_[p] := PadicInt.Coe.ringHom
  have hbi : Function.Injective (ι.comp b) := by
    have hcomp : ι.comp b =
        (MvPolynomial.aeval (fun i => (x i : ℚ_[p]))).toRingHom.comp
          (MvPolynomial.map (algebraMap ℤ ℚ)) := by
      apply MvPolynomial.ringHom_ext
      · intro z
        exact RingHom.congr_fun (Subsingleton.elim ((ι.comp b).comp MvPolynomial.C)
          (((MvPolynomial.aeval (fun i => (x i : ℚ_[p]))).toRingHom.comp
            (MvPolynomial.map (algebraMap ℤ ℚ))).comp MvPolynomial.C)) z
      · intro i
        change ι ((MvPolynomial.aeval x) (MvPolynomial.X i)) =
          (MvPolynomial.aeval (fun i => (x i : ℚ_[p])))
            (MvPolynomial.map (algebraMap ℤ ℚ) (MvPolynomial.X i))
        rw [MvPolynomial.map_X, MvPolynomial.aeval_X, MvPolynomial.aeval_X]
        rfl
    rw [hcomp]
    exact (algebraicIndependent_iff_injective_aeval.mp hInd).comp
      (MvPolynomial.map_injective (algebraMap ℤ ℚ) Int.cast_injective)
  let _ : Algebra B S := g.toAlgebra
  let _ : Algebra.Etale B S := RingHom.etale_algebraMap.mp hg
  have hfi : Function.Injective (ι.comp f) := by
    apply Algebra.FormallyUnramified.injective_of_injective_base (B := B)
    change Function.Injective ((ι.comp f).comp g)
    rw [RingHom.comp_assoc, hfg]
    exact hbi
  have hAS : Function.Injective (algebraMap A S) :=
    IsLocalization.injective S (powers_le_nonZeroDivisors_of_noZeroDivisors hd₀)
  have hfi' : Function.Injective f := fun a b e => hfi (congrArg ι e)
  refine ⟨f.comp (algebraMap A S), hfi'.comp hAS, ?_⟩
  rw [← RingHom.comp_assoc, hf]
  exact IsLocalization.Away.lift_comp d hu

end PadicInt

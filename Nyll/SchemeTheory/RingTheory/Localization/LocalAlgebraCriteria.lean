/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.Module.FinitePresentation
public import Mathlib.Algebra.Polynomial.Expand
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Mathlib.RingTheory.AdicCompletion.Basic
public import Mathlib.RingTheory.Finiteness.Finsupp
public import Mathlib.RingTheory.LocalRing.Module
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import Mathlib.RingTheory.Localization.Module
public import Mathlib.RingTheory.Noetherian.Basic
public import Mathlib.RingTheory.Spectrum.Prime.FreeLocus
public import Mathlib.Tactic.Ring
import Mathlib.RingTheory.AdicCompletion.Functoriality
import Mathlib.RingTheory.AdicCompletion.Noetherian
import Mathlib.RingTheory.Ideal.Quotient.Noetherian
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.IntegralClosure.Algebra.Ideal
import Mathlib.RingTheory.Nakayama
import StacksFrontier.RingTheory.EssentialFiniteness.ArtinianTarget

/-!
# Local bases and finite quotients

Local bases of finitely presented modules and finite quotients of local algebras.
-/

@[expose] public section

section

open TensorProduct

universe u

/-- The specified sections give a basis on a principal neighbourhood of the point.
Use the tensor model of the stalk for both the sections and their source. -/
theorem
  _root_.Module.FinitePresentation.exists_notMem_basis_localizedModule_of_basis_residueField_tensor
    {T : Type u} [CommRing T] {M : Type u} [AddCommGroup M] [Module T M]
    [Module.FinitePresentation T M]
    (p : Ideal T) [hp : p.IsPrime] (hfree : (⟨p, hp⟩ : PrimeSpectrum T) ∈ Module.freeLocus T M)
    {ι : Type} [Finite ι] (m : ι → M)
    (b : Module.Basis ι p.ResidueField (p.ResidueField ⊗[T] M))
    (hb : ∀ i, b i = (1 : p.ResidueField) ⊗ₜ[T] m i) :
    ∃ (t : T) (_ : t ∉ p)
      (b' : Module.Basis ι (Localization.Away t) (LocalizedModule (Submonoid.powers t) M)),
      ∀ i, b' i = LocalizedModule.mkLinearMap (Submonoid.powers t) M (m i) := by
  classical
  let R := Localization.AtPrime p
  let κ := p.ResidueField
  have : Module.Free R (R ⊗[T] M) :=
    (Module.mem_freeLocus_iff_tensor ⟨p, hp⟩ R).mp hfree
  let v : ι → R ⊗[T] M := fun i => 1 ⊗ₜ[T] m i
  let c := b.map (AlgebraTensorModule.cancelBaseChange T R κ κ M).symm
  have hc : TensorProduct.mk R κ (R ⊗[T] M) 1 ∘ v = ⇑c := by
    funext i
    simp only [c, Module.Basis.map_apply, hb, AlgebraTensorModule.cancelBaseChange_symm_tmul,
      Function.comp_apply, v, TensorProduct.mk_apply]
  obtain ⟨d, hd⟩ := Module.exists_basis_of_basis_baseChange (R := R) v
    (by rw [hc]; exact c.linearIndependent) (by rw [hc]; exact c.span_eq)
    (Module.Flat.rTensor_preserves_injective_linearMap _ Subtype.val_injective)
  let : Fintype ι := Fintype.ofFinite ι
  let F := ι →₀ T
  let a : Module.Basis ι T F := Finsupp.basisSingleOne
  let L := a.constr T m
  let j := TensorProduct.mk T R F 1
  let k := TensorProduct.mk T R M 1
  let e := (a.baseChange R).equiv d (Equiv.refl ι)
  have compat : IsLocalizedModule.map p.primeCompl j k L =
      e.toLinearMap.restrictScalars T := by
    apply IsLocalizedModule.ext p.primeCompl j (IsLocalizedModule.map_units k)
    rw [IsLocalizedModule.map_comp]
    apply a.ext
    intro i
    change k (a.constr T m (a i)) = e (j (a i))
    have hei : e (j (a i)) = d i := by
      simpa only [Module.Basis.baseChange_apply, Equiv.refl_apply] using!
        (a.baseChange R).equiv_apply i d (Equiv.refl ι)
    rw [Module.Basis.constr_basis, hei]
    exact (hd i).symm
  obtain ⟨t, ht, h⟩ := Module.FinitePresentation.exists_notMem_bijective L p j k
    (by rw [compat]; exact e.bijective)
  let S := Submonoid.powers t
  let a' := a.ofIsLocalizedModule (Localization S) S (LocalizedModule.mkLinearMap S F)
  let iso := LinearEquiv.ofBijective (LocalizedModule.map S L) h
  refine ⟨t, ht, a'.map iso, fun i => ?_⟩
  simp only [Module.Basis.map_apply, a', Module.Basis.ofIsLocalizedModule_apply,
    iso, LinearEquiv.ofBijective_apply, LocalizedModule.mkLinearMap_apply,
    LocalizedModule.map_mk, L, Module.Basis.constr_basis]

end

section

theorem _root_.IsLocalRing.moduleFinite_quotient_maximalIdeal_pow_of_residueField_map_surjective
    {R S : Type*} [CommRing R] [CommRing S] [IsNoetherianRing S]
    [IsLocalRing R] [IsLocalRing S] [Algebra R S] [IsLocalHom (algebraMap R S)]
    (hres : Function.Surjective (IsLocalRing.ResidueField.map (algebraMap R S))) (k : ℕ) :
    Module.Finite R (S ⧸ IsLocalRing.maximalIdeal S ^ k) := by
  cases k with
  | zero =>
    have : Subsingleton (S ⧸ IsLocalRing.maximalIdeal S ^ 0) :=
      Ideal.Quotient.subsingleton_iff.mpr (by rw [pow_zero, Ideal.one_eq_top])
    exact Module.Finite.of_surjective (Algebra.linearMap R (S ⧸ IsLocalRing.maximalIdeal S ^ 0))
      (fun _ => ⟨0, Subsingleton.elim _ _⟩)
  | succ k =>
    let I := IsLocalRing.maximalIdeal S ^ (k + 1)
    let q := Ideal.Quotient.mk I
    have hI : I ≠ ⊤ :=
      ne_top_of_le_ne_top (IsLocalRing.maximalIdeal.isMaximal S).ne_top
        (Ideal.pow_le_self (Nat.succ_ne_zero k))
    have : Nontrivial (S ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr hI
    have hq : Function.Surjective q := Ideal.Quotient.mk_surjective
    have : IsLocalRing (S ⧸ I) := IsLocalRing.of_surjective' q hq
    have : IsLocalHom q := IsLocalHom.of_surjective q hq
    have hnil : IsNilpotent (IsLocalRing.maximalIdeal (S ⧸ I)) := by
      use k + 1
      rw [← IsLocalRing.map_maximalIdeal_of_surjective q hq, ← Ideal.map_pow]
      change Ideal.map (Ideal.Quotient.mk I) I = ⊥
      rw [Ideal.map_eq_bot_iff_le_ker, Ideal.mk_ker]
    have : IsArtinianRing (S ⧸ I) :=
      (isArtinianRing_iff_isNilpotent_maximalIdeal (S ⧸ I)).2 hnil
    have hsurj : Function.Surjective
        ((IsLocalRing.residue (S ⧸ I)).comp (algebraMap R (S ⧸ I))) := by
      intro y
      obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective y
      obtain ⟨s, rfl⟩ := hq x
      obtain ⟨a, ha⟩ := hres (IsLocalRing.residue S s)
      obtain ⟨r, rfl⟩ := IsLocalRing.residue_surjective a
      rw [IsLocalRing.ResidueField.map_residue] at ha
      refine ⟨r, ?_⟩
      change IsLocalRing.residue (S ⧸ I) (q (algebraMap R S r)) =
        IsLocalRing.residue (S ⧸ I) (q s)
      simpa only [IsLocalRing.ResidueField.map_residue] using
        congrArg (IsLocalRing.ResidueField.map q) ha
    exact RingHom.finite_algebraMap.mp
      ((finite_iff_residue_finite (algebraMap R (S ⧸ I))).2
        (RingHom.Finite.of_surjective _ hsurj))

end

namespace IsLocalRing

open Polynomial

/-- In a finite quotient of an algebra over a local ring, an element with a power
in the extended maximal ideal satisfies a monic equation with lower coefficients
in the maximal ideal of the base. -/
theorem exists_monic_coeff_mem_maximalIdeal_aeval_mem_span_of_pow_mem
    {A S : Type*} [CommRing A] [IsLocalRing A] [CommRing S] [Algebra A S]
    (h T : S) [Module.Finite A (S ⧸ Ideal.span ({h} : Set S))]
    (hnil : ∃ k : ℕ, (Ideal.Quotient.mk (Ideal.span ({h} : Set S)) T) ^ k ∈
      (maximalIdeal A).map (algebraMap A (S ⧸ Ideal.span ({h} : Set S)))) :
    ∃ P : Polynomial A, P.Monic ∧ (∀ i : ℕ, i < P.natDegree → P.coeff i ∈ maximalIdeal A) ∧
      Polynomial.aeval T P ∈ Ideal.span ({h} : Set S) := by
  let I := Ideal.span ({h} : Set S)
  let t := Ideal.Quotient.mk I T
  obtain ⟨k, hk⟩ := hnil
  have hk' : t ^ (k + 1) ∈ (maximalIdeal A).map (algebraMap A (S ⧸ I)) := by
    rw [pow_succ']
    exact Ideal.mul_mem_left _ _ hk
  obtain ⟨p, hp, hp_zero, hp_coeff⟩ :=
    Polynomial.exists_monic_aeval_eq_zero_forall_mem_of_mem_map hk'
  refine ⟨expand A (k + 1) p, hp.expand (Nat.succ_pos k), ?_, ?_⟩
  · intro i hi
    rw [coeff_expand (Nat.succ_pos k)]
    by_cases hdiv : k + 1 ∣ i
    · rw [ite_eq_left hdiv]
      have hi' : i / (k + 1) < p.natDegree := by
        rw [natDegree_expand] at hi
        exact Nat.div_lt_of_lt_mul (by rwa [mul_comm] at hi)
      exact hp_coeff _ hi'.ne
    · rw [ite_eq_right hdiv]
      exact Ideal.zero_mem _
  · apply Ideal.Quotient.eq_zero_iff_mem.mp
    rw [← Ideal.Quotient.mkₐ_eq_mk A, ← aeval_algHom_apply,
      Ideal.Quotient.mkₐ_eq_mk, expand_aeval]
    exact hp_zero

/-- If the base map into a finite quotient is injective and generates the quotient
modulo the extended maximal ideal, there is a retraction of the algebra with the
given principal kernel. -/
theorem exists_ringHom_comp_algebraMap_eq_and_ker_eq_span_of_injective_of_finite
    {A S : Type*} [CommRing A] [IsLocalRing A] [CommRing S] [Algebra A S] (t : S)
    [Module.Finite A (S ⧸ Ideal.span ({t} : Set S))]
    (hinj : Function.Injective (algebraMap A (S ⧸ Ideal.span ({t} : Set S))))
    (hfib : ∀ s : S, ∃ a : A,
      s - algebraMap A S a ∈ Ideal.span ({t} : Set S) ⊔ (maximalIdeal A).map (algebraMap A S)) :
    ∃ χ : S →+* A, (∀ a : A, χ (algebraMap A S a) = a) ∧
      RingHom.ker χ = Ideal.span ({t} : Set S) := by
  let I := Ideal.span ({t} : Set S)
  let Q := S ⧸ I
  let q := Ideal.Quotient.mk I
  let m := maximalIdeal A
  have hmap : (I ⊔ m.map (algebraMap A S)).map q = m.map (algebraMap A Q) := by
    calc
      _ = ⊥ ⊔ m.map (q.comp (algebraMap A S)) := by
        rw [Ideal.map_sup, Ideal.map_quotient_self, Ideal.map_map]
      _ = _ := bot_sup_eq _
  have hsurj : Function.Surjective (algebraMap A Q) := by
    refine LinearMap.surjective_of_surjective_comp_mkQ (Algebra.linearMap A Q) m
      (ringJacobson_eq_maximalIdeal A).ge ?_
    intro y
    obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ y
    obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨a, ha⟩ := hfib s
    refine ⟨a, (Submodule.Quotient.eq _).mpr ?_⟩
    rw [Ideal.smul_top_eq_map, Submodule.restrictScalars_mem]
    change q (algebraMap A S a) - q s ∈ m.map (algebraMap A Q)
    rw [← map_sub, ← hmap, ← neg_sub s (algebraMap A S a)]
    exact Ideal.mem_map_of_mem _ (neg_mem ha)
  let e : A ≃+* Q := RingEquiv.ofBijective (algebraMap A Q) ⟨hinj, hsurj⟩
  exact ⟨e.symm.toRingHom.comp q, fun a => e.symm_apply_apply a,
    (RingHom.ker_equiv_comp q e.symm).trans (Ideal.mk_ker (I := I))⟩

end IsLocalRing

namespace IsLocalRing

universe u v

/-- Surjectivity on the residue field and cotangent space implies surjectivity
onto the quotient of the Noetherian local target. -/
theorem mk_comp_algebraMap_surjective_of_maximalIdeal_le
    {𝒪 : Type u} {A : Type v} [CommRing 𝒪] [IsLocalRing 𝒪] [IsPrecomplete (IsLocalRing.maximalIdeal
      𝒪) 𝒪]
    [CommRing A] [Algebra 𝒪 A] [IsLocalRing A] [IsNoetherianRing A]
    (hres : Function.Surjective (⇑(IsLocalRing.residue A) ∘ ⇑(algebraMap 𝒪 A)))
    {J : Ideal A}
    (hle : IsLocalRing.maximalIdeal A ≤
      J ⊔ IsLocalRing.maximalIdeal A ^ 2 ⊔ (IsLocalRing.maximalIdeal 𝒪).map (algebraMap 𝒪 A)) :
    Function.Surjective (⇑(Ideal.Quotient.mk J) ∘ ⇑(algebraMap 𝒪 A)) := by
  by_cases hJ : J = ⊤
  · have : Subsingleton (A ⧸ J) := Ideal.Quotient.subsingleton_iff.mpr hJ
    intro z
    exact ⟨0, Subsingleton.elim _ _⟩
  let m := maximalIdeal A
  let I := maximalIdeal 𝒪
  let f := algebraMap 𝒪 A
  let q := Ideal.Quotient.mk J
  let g := q.comp f
  have hfker : RingHom.ker ((residue A).comp f) = I :=
    ker_eq_maximalIdeal ((residue A).comp f) hres
  have hfmap : I.map f ≤ m := by
    rw [Ideal.map_le_iff_le_comap]
    change I ≤ (maximalIdeal A).comap f
    rw [← ker_residue (R := A), RingHom.comap_ker, hfker]
  have hN : m ≤ (J ⊔ I.map f) ⊔ m • m := by
    refine hle.trans (le_of_eq ?_)
    rw [Ideal.smul_eq_mul, ← pow_two, sup_right_comm]
  have hsup : J ⊔ I.map f = m :=
    le_antisymm (sup_le (le_maximalIdeal hJ) hfmap)
      (Submodule.le_of_le_smul_of_le_jacobson (IsNoetherian.noetherian _)
        (ringJacobson_eq_maximalIdeal A).ge hN)
  have hmap : I.map g = (I.map f).map q := (Ideal.map_map f q).symm
  let e : ((A ⧸ J) ⧸ I.map g) ≃+* A ⧸ m :=
    (Ideal.quotEquivOfEq hmap).trans
      ((DoubleQuot.quotQuotEquivQuotSup J (I.map f)).trans (Ideal.quotEquivOfEq hsup))
  have he (a : A) : e (Ideal.Quotient.mk (I.map g) (q a)) = residue A a := rfl
  have : Nontrivial (A ⧸ m) := Ideal.Quotient.nontrivial_iff.mpr (maximalIdeal.isMaximal A).ne_top
  have hproper : I.map g ≠ ⊤ := Ideal.Quotient.nontrivial_iff.mp e.toEquiv.nontrivial
  have : Nontrivial (A ⧸ J) := Ideal.Quotient.nontrivial_iff.mpr hJ
  have : IsLocalRing (A ⧸ J) := IsLocalRing.of_surjective' q Ideal.Quotient.mk_surjective
  have : IsHausdorff (I.map g) (A ⧸ J) := IsHausdorff.of_isLocalRing _ _ hproper
  change Function.Surjective g
  refine surjective_of_mk_map_comp_surjective (I := I) g ?_
  intro z
  obtain ⟨a, ha⟩ := hres (e z)
  exact ⟨a, e.injective ((he (f a)).trans ha)⟩

end IsLocalRing

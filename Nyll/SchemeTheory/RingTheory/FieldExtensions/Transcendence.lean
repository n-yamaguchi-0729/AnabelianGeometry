/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.RingTheory.Algebraic.Integral
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import Mathlib.RingTheory.FiniteStability
public import Mathlib.RingTheory.Finiteness.Quotient
public import Mathlib.RingTheory.Flat.Localization
public import Mathlib.RingTheory.Flat.Stability
public import Mathlib.RingTheory.Ideal.GoingDown
public import Mathlib.RingTheory.Ideal.GoingUp
public import Mathlib.RingTheory.Ideal.MinimalPrime.Basic
public import Mathlib.RingTheory.Ideal.Over
public import Mathlib.RingTheory.KrullDimension.Field
public import Mathlib.RingTheory.KrullDimension.Polynomial
public import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.NoetherNormalization
public import Mathlib.RingTheory.TensorProduct.Maps
public import Mathlib.Tactic.Choose
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Util.WithWeakNamespace
public import Nyll.SchemeTheory.RingTheory.Dimension.AffineDomain
public import Nyll.SchemeTheory.RingTheory.AlgebraNeZeroAlgebraicIndependentIsIntegralPowSmul
import StacksFrontier.RingTheory.KrullDimension.IntegralExtension
import StacksFrontier.RingTheory.KrullDimension.BaseChange
import StacksFrontier.RingTheory.LocalRing.ResidueField.FiberBaseChange
import StacksFrontier.RingTheory.Spectrum.Prime.FiberLocalization

/-!
# Transcendence degree of tensor products and Krull dimension
-/

@[expose] public section

namespace AbelianVarieties.NOSProofs.TensorTranscendence.TensorPrimes

/-- Transport a Noether normalization after specializing the base away from
its chosen denominator. -/
theorem isAlgebraic_quotient_of_noether {E₀ E₀' C C' : Type*} [CommRing E₀] [CommRing E₀']
    [IsDomain E₀']
    [CommRing C] [CommRing C'] [IsDomain C']
    [Algebra E₀ C] [Algebra E₀' C'] [FaithfulSMul E₀' C'] (πR : E₀ →+* E₀') (πC : C →+* C')
    (hπ : ∀ x : E₀, πC (algebraMap E₀ C x) = algebraMap E₀' C' (πR x)) (hπsurj :
        Function.Surjective πC)
    {d : ℕ} (z : Fin d → C) (r : E₀) (hr : πR r ≠ 0)
    (hint : ∀ c : C, ∃ n : ℕ, IsIntegral (Algebra.adjoin E₀ (Set.range z)) (r ^ n • c)) :
    ∀ x ∈ (⊤ : Subalgebra E₀' C'), IsAlgebraic (Algebra.adjoin E₀' (Set.range (fun i => πC (z i))))
        x := by
  let D := Algebra.adjoin E₀ (Set.range z)
  let U := Algebra.adjoin E₀' (Set.range (πC ∘ z))
  let _ : Algebra E₀ E₀' := πR.toAlgebra
  let _ : Algebra E₀ C' := ((algebraMap E₀' C').comp πR).toAlgebra
  have : IsScalarTower E₀ E₀' C' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let g : C →ₐ[E₀] C' := { πC with commutes' := hπ }
  have le : D ≤ (U.restrictScalars E₀).comap g := by
    apply Algebra.adjoin_le
    rintro _ ⟨i, rfl⟩
    exact (show πC (z i) ∈ U from Algebra.subset_adjoin ⟨i, rfl⟩)
  let j : D →+* U := (πC.comp (algebraMap D C)).codRestrict U.toSubring (fun x => le x.property)
  intro x _
  obtain ⟨y, rfl⟩ := hπsurj x
  obtain ⟨m, hm⟩ := hint y
  have image := IsIntegral.map_of_comp_eq j πC (RingHom.ext fun _ => rfl) hm
  have nz : algebraMap E₀' U (πR r) ^ m ≠ 0 := by
    apply pow_ne_zero
    intro eq
    apply hr
    apply FaithfulSMul.algebraMap_injective E₀' C'
    rw [map_zero, IsScalarTower.algebraMap_apply E₀' U C', eq, map_zero]
  apply IsAlgebraic.of_smul (mem_nonZeroDivisors_of_ne_zero nz)
  rw [Algebra.smul_def, map_pow, ← IsScalarTower.algebraMap_apply E₀' U C']
  rw [Algebra.smul_def, map_mul, hπ, map_pow, map_pow] at image
  exact image.isAlgebraic

end AbelianVarieties.NOSProofs.TensorTranscendence.TensorPrimes

section

open TensorProduct Algebra

universe u

attribute [local instance] Algebra.TensorProduct.rightAlgebra

/-- Inside the fibre, the order on primes is exactly the order on primes
over the base point. Minimality in that order tests minimality over the
extended ideal because all smaller primes containing the ideal still lie over p. -/
private theorem fibre_height_zero {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
    (p : Ideal R) [p.IsPrime] (q : Ideal S) [q.IsPrime] [q.LiesOver p]
    (Q : Ideal (p.Fiber S)) [Q.IsPrime]
    (eq : Q.comap Algebra.TensorProduct.includeRight.toRingHom = q) :
    Q.height = 0 ↔ q ∈ (p.map (algebraMap R S)).minimalPrimes := by
  let e := PrimeSpectrum.primesOverOrderIsoFiber R S p
  let y : PrimeSpectrum (p.Fiber S) := ⟨Q, inferInstance⟩
  let x : p.primesOver S := ⟨q, inferInstance, inferInstance⟩
  have h : e.symm y = x := Subtype.ext eq
  have over : p = q.comap (algebraMap R S) := Ideal.LiesOver.over
  rw [Ideal.height_eq_zero_iff]
  constructor
  · intro minimal
    refine ⟨⟨inferInstance, Ideal.map_le_iff_le_comap.mpr over.le⟩, ?_⟩
    rintro P ⟨hp, he⟩ hP
    have lies : P.LiesOver p :=
      ⟨le_antisymm (Ideal.map_le_iff_le_comap.mp he) ((Ideal.comap_mono hP).trans over.ge)⟩
    let z : p.primesOver S := ⟨P, hp, lies⟩
    have zy : e z ≤ y := by
      rw [← e.symm.le_iff_le, e.symm_apply_apply, h]
      exact (show z ≤ x from hP)
    have yz : y ≤ e z := minimal.2 ⟨(e z).isPrime, bot_le⟩ zy
    have y' := e.symm.monotone yz
    rw [h, e.symm_apply_apply] at y'
    exact y'
  · intro minimal
    refine ⟨⟨inferInstance, bot_le⟩, ?_⟩
    rintro P ⟨hp, _⟩ hP
    let z : PrimeSpectrum (p.Fiber S) := ⟨P, hp⟩
    have zx : e.symm z ≤ x := (e.symm.monotone (show z ≤ y from hP)).trans_eq h
    have le : p ≤ (e.symm z).val.comap (algebraMap R S) := (e.symm z).property.2.over.le
    have xz : x ≤ e.symm z :=
      minimal.2 ⟨(e.symm z).property.1, Ideal.map_le_iff_le_comap.mpr le⟩ zx
    exact e.symm.le_iff_le.mp (h.le.trans xz)

/-- The residue field of a fibre prime and the quotient of the original
algebra have the same relative transcendence degree. Every element of the
fibre acquires a representative from the algebra after multiplying by a
nonzero base coefficient. -/
private theorem trdeg_fibre {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
    (p : Ideal R) [p.IsPrime] (q : Ideal S) [q.IsPrime] [q.LiesOver p]
    (Q : Ideal (p.Fiber S)) [Q.IsPrime]
    (eq : Q.comap Algebra.TensorProduct.includeRight.toRingHom = q) :
    @trdeg p.ResidueField Q.ResidueField _ _
      (IsLocalRing.ResidueField.algebra (Localization.AtPrime Q)) = trdeg (R ⧸ p) (S ⧸ q) := by
  let F := p.Fiber S
  let V := F ⧸ Q
  let E := R ⧸ p
  let D := S ⧸ q
  let K := p.ResidueField
  have : Q.LiesOver q := ⟨eq.symm⟩
  let : Algebra K Q.ResidueField := IsLocalRing.ResidueField.algebra (Localization.AtPrime Q)
  let : Algebra E V := Ideal.Quotient.algebraOfLiesOver Q p
  let : Algebra K V := Ideal.Quotient.algebra K
  let : SMul E V := (inferInstance : Algebra E V).toSMul
  let : SMul K V := (inferInstance : Algebra K V).toSMul
  have : IsScalarTower E D V := by
    refine IsScalarTower.of_algebraMap_eq (R := E) (S := D) (A := V) ?_
    intro x
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective (I := p) x
    exact congrArg (Ideal.Quotient.mk Q) (IsScalarTower.algebraMap_apply R S F r)
  have : IsScalarTower E K V := by
    refine IsScalarTower.of_algebraMap_eq (R := E) (S := K) (A := V) ?_
    intro x
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective (I := p) x
    exact congrArg (Ideal.Quotient.mk Q) (IsScalarTower.algebraMap_apply R K F r)
  have : Algebra.IsAlgebraic D V := by
    constructor
    intro y
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨r, hr, z, h⟩ := Ideal.Fiber.exists_smul_eq_one_tmul p x
    have nz : Ideal.Quotient.mk q (algebraMap R S r) ≠ 0 := by
      rw [Ne, Ideal.Quotient.eq_zero_iff_mem]
      change r ∉ q.under R
      rwa [← (Ideal.LiesOver.over (P := q) (p := p))]
    apply _root_.IsAlgebraic.of_smul (mem_nonZeroDivisors_of_ne_zero nz)
    rw [Algebra.smul_def, Ideal.Quotient.algebraMap_mk_of_liesOver, ← map_mul,
      ← IsScalarTower.algebraMap_apply R S F, ← Algebra.smul_def, h]
    exact isAlgebraic_algebraMap (Ideal.Quotient.mk q z)
  have : Algebra.IsAlgebraic E K := IsLocalization.isAlgebraic K (nonZeroDivisors E)
  have : Algebra.IsAlgebraic V Q.ResidueField :=
    IsLocalization.isAlgebraic Q.ResidueField (nonZeroDivisors V)
  have a := trdeg_add_eq E D (A := V)
  have b := trdeg_add_eq E K (A := V)
  have : FaithfulSMul V Q.ResidueField :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr (IsFractionRing.injective V Q.ResidueField)
  have c := trdeg_add_eq K V (A := Q.ResidueField)
  rw [trdeg_eq_zero (R := D) (A := V), add_zero] at a
  rw [trdeg_eq_zero (R := E) (A := K), zero_add] at b
  rw [trdeg_eq_zero (R := V) (A := Q.ResidueField), add_zero] at c
  exact c.symm.trans (b.trans a.symm)

/-- The height term in Stacks 0CWE measures the precise drop in degree. -/
private theorem compare_degree {a b : Cardinal.{u}} (hb : b < Cardinal.aleph0) {n : ℕ∞}
    (h : n + Cardinal.toENat a = Cardinal.toENat b) : a ≤ b ∧ (n = 0 ↔ a = b) := by
  have le := (Cardinal.toENat_le_iff_of_lt_aleph0 hb).mp
    ((le_add_self : Cardinal.toENat a ≤ n + Cardinal.toENat a).trans h.le)
  refine ⟨le, ?_, ?_⟩
  · intro hn
    rw [hn, zero_add] at h
    exact le_antisymm le ((Cardinal.toENat_le_iff_of_lt_aleph0 (lt_of_le_of_lt le hb)).mp h.ge)
  · rintro rfl
    obtain ⟨m, rfl⟩ := Cardinal.lt_aleph0.mp hb
    rw [Cardinal.toENat_nat] at h
    exact ENat.add_left_injective_of_ne_top (ENat.natCast_ne_top m) (h.trans (zero_add _).symm)

theorem Algebra.TensorProduct.trdeg_quotient_le_and_mem_minimalPrimes_iff_of_mem_minimalPrimes
    {R A A' : Type u} [CommRing R] [CommRing A] [CommRing A'] [Algebra R A] [Algebra R A']
    [Algebra.FiniteType R A']
    (𝔓 : Ideal (A ⊗[R] A')) [𝔓.IsPrime]
    (h : 𝔓.comap (Algebra.TensorProduct.includeRight (R := R) (A := A) (B := A')).toRingHom ∈
      ((𝔓.under R).map (algebraMap R A')).minimalPrimes) :
    Algebra.trdeg (A ⧸ 𝔓.under A) ((A ⊗[R] A') ⧸ 𝔓) ≤
        Algebra.trdeg
          (R ⧸ (𝔓.comap (Algebra.TensorProduct.includeRight (R := R) (A := A) (B :=
              A')).toRingHom).under R)
          (A' ⧸ 𝔓.comap (Algebra.TensorProduct.includeRight (R := R) (A := A) (B := A')).toRingHom)
              ∧
      (𝔓 ∈ ((𝔓.under A).map (algebraMap A (A ⊗[R] A'))).minimalPrimes ↔
        Algebra.trdeg (A ⧸ 𝔓.under A) ((A ⊗[R] A') ⧸ 𝔓) =
          Algebra.trdeg
            (R ⧸ (𝔓.comap (Algebra.TensorProduct.includeRight (R := R) (A := A) (B :=
                A')).toRingHom).under R)
            (A' ⧸ 𝔓.comap (Algebra.TensorProduct.includeRight (R := R) (A := A) (B :=
                A')).toRingHom)) := by
  let T := A ⊗[R] A'
  let p := 𝔓.under A
  let q := 𝔓.comap (Algebra.TensorProduct.includeRight : A' →ₐ[R] T).toRingHom
  let r := q.under R
  have base : r = 𝔓.under R := Ideal.under_under (B := A') 𝔓
  have : p.LiesOver r := ⟨base.trans (Ideal.under_under (B := A) 𝔓).symm⟩
  let _ : Algebra (Localization.AtPrime r) (Localization.AtPrime p) :=
    Localization.AtPrime.algebraOfLiesOver r p
  let U := r.Fiber A'
  let V := p.Fiber T
  let _ : Algebra U V := Ideal.Fiber.baseChangeAlgebra R A A' T r p
  have : IsScalarTower r.ResidueField U V := Ideal.Fiber.isScalarTower_baseChange R A A' T r p
  have : Algebra.IsPushout r.ResidueField p.ResidueField U V :=
    Ideal.Fiber.isPushout_baseChange R A A' T r p
  let P := Ideal.Fiber.primeOfLiesOver p 𝔓
  let Q := P.under U
  have hp : P.comap Algebra.TensorProduct.includeRight.toRingHom = 𝔓 :=
    Ideal.Fiber.comap_primeOfLiesOver p 𝔓
  have hq : Q.comap Algebra.TensorProduct.includeRight.toRingHom = q := by
    ext x
    change algebraMap U V (Algebra.TensorProduct.includeRight x) ∈ P ↔ algebraMap A' T x ∈ 𝔓
    rw [Ideal.Fiber.algebraMap_baseChange_includeRight R A A' T r p]
    exact (show algebraMap A' T x ∈ P.comap Algebra.TensorProduct.includeRight.toRingHom ↔ _ by
      rw [hp])
  have minimal : q ∈ (r.map (algebraMap R A')).minimalPrimes := by
    rw [base]
    exact h
  have zero := (fibre_height_zero r q Q hq).mpr minimal
  obtain ⟨dim, degree⟩ :=
    (Algebra.IsPushout.height_fiber_add_height_eq_and_add_trdeg_eq
      r.ResidueField p.ResidueField U V).1 Q P
  rw [zero, add_zero] at dim
  rw [dim] at degree
  have degree' : P.height + Cardinal.toENat (trdeg (A ⧸ p) (T ⧸ 𝔓)) =
      Cardinal.toENat (trdeg (R ⧸ r) (A' ⧸ q)) := by
    rw [← trdeg_fibre p 𝔓 P hp, ← trdeg_fibre r q Q hq]
    exact degree
  have : Algebra.FiniteType (R ⧸ r) (A' ⧸ q) :=
    Algebra.FiniteType.of_restrictScalars_finiteType R _ _
  have finite : trdeg (R ⧸ r) (A' ⧸ q) < Cardinal.aleph0 := trdeg_lt_aleph0_of_finiteType
  have result := compare_degree finite degree'
  exact ⟨result.1, (fibre_height_zero p 𝔓 P hp).symm.trans result.2⟩

end

namespace AbelianVarieties.NOSProofs.FiniteTypeDimension.Algebra.RingKrullDimEqTrdeg

universe u v

theorem ringKrullDim_mvPolynomial_fin (k : Type u) [Field k] (s : ℕ) :
    ringKrullDim (MvPolynomial (Fin s) k) = s := by
  simpa only [ringKrullDim_eq_zero_of_field, zero_add, ENat.card_eq_coe_fintype_card,
    Fintype.card_fin, WithBot.coe_natCast] using
    (MvPolynomial.ringKrullDim_of_isNoetherianRing (ι := Fin s) (R := k))

theorem isTranscendenceBasis_of_injective_of_isIntegral (k : Type u) (A : Type v) [Field k]
    [CommRing A] [IsDomain A] [Algebra k A] (s : ℕ) (g : MvPolynomial (Fin s) k →ₐ[k] A)
    (hinj : Function.Injective g) (hint : g.IsIntegral) :
    IsTranscendenceBasis k (fun i : Fin s => g (MvPolynomial.X i)) := by
  have independent := (MvPolynomial.algebraicIndependent_X (Fin s) k).map' (f := g) hinj
  refine independent.isTranscendenceBasis_iff_isAlgebraic.mpr ?_
  have evaluation : MvPolynomial.aeval (g ∘ MvPolynomial.X) = g := by
    ext i
    exact MvPolynomial.aeval_X _ i
  rw [Algebra.adjoin_range_eq_range_aeval, evaluation]
  have : Algebra.IsIntegral g.range A :=
    ⟨fun a => RingHom.IsIntegralElem.of_comp (f := g.rangeRestrict.toRingHom)
      (g := algebraMap g.range A) (hint a)⟩
  exact Algebra.IsIntegral.isAlgebraic

end AbelianVarieties.NOSProofs.FiniteTypeDimension.Algebra.RingKrullDimEqTrdeg

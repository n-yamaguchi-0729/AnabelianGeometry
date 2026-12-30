/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import StacksFrontier.RingTheory.Valuation.TranscendentalResidueRatio

public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
public import Mathlib.RingTheory.Localization.AsSubring
public import Mathlib.RingTheory.Valuation.LocalSubring
public import Mathlib.Tactic.Choose
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Nyll.SchemeTheory.RingTheory.FieldExtensions.Transcendence
public import Nyll.SchemeTheory.RingTheory.Dimension.IdealHeightAddKrullDimensionQuotientEqKrullDimension
import Mathlib.Algebra.GroupWithZero.Associated
import Mathlib.Data.ENat.Monoid
import Nyll.ValuedFieldTheory.Valuation.Subring.AlgebraicCoarsening
import StacksFrontier.RingTheory.Spectrum.Prime.LocalDimension
import StacksFrontier.RingTheory.Valuation.AbhyankarValueGroup

import Mathlib.RingTheory.MvPolynomial.Basic
import Nyll.ValuedFieldTheory.Valuation.Subring.Nonunits
import StacksFrontier.RingTheory.AffineBlowup.Valuation
import Nyll.ValuedFieldTheory.Valuation.FiniteResidueExtension

/-! # Valuation centres and independent residue families -/

@[expose] public section

open IsLocalRing Cardinal

universe u v w

/-- A fraction with both numerator and inverse integral away from one prime
has a unit coefficient after removing an integral power of that prime. -/
theorem IsNoetherianRing.exists_unit_mul_zpow_eq_of_span_singleton_isPrime
    {A : Type*} [CommRing A] [IsDomain A] [IsNoetherianRing A]
    {K : Type*} [Field K] [Algebra A K] [IsFractionRing A K]
    (π : A) (hπ : (Ideal.span {π}).IsPrime) (hπ0 : π ≠ 0)
    (a : K) (hab : ∃ (m : ℕ) (b : A), a * algebraMap A K π ^ m = algebraMap A K b)
    (hac : ∃ (m : ℕ) (c : A), a⁻¹ * algebraMap A K π ^ m = algebraMap A K c) (ha0 : a ≠ 0) :
    ∃ (n : ℤ) (u : Aˣ), a = algebraMap A K (u : A) * algebraMap A K π ^ n := by
  obtain ⟨m, b, left⟩ := hab
  obtain ⟨n, c, right⟩ := hac
  let j := algebraMap A K
  have nz : j π ≠ 0 := (map_ne_zero_iff j (IsFractionRing.injective A K)).mpr hπ0
  have divides : b ∣ π ^ (m + n) := by
    refine ⟨c, IsFractionRing.injective A K ?_⟩
    rw [map_mul, ← left, ← right, mul_mul_mul_comm, mul_inv_cancel₀ ha0, one_mul,
      map_pow, pow_add]
  obtain ⟨i, _, assoc⟩ := (dvd_prime_pow ((Ideal.span_singleton_prime hπ0).mp hπ) _).mp divides
  obtain ⟨u, hu⟩ := assoc.symm
  refine ⟨(i : ℤ) - m, u, mul_right_cancel₀ (pow_ne_zero m nz) ?_⟩
  change a * j π ^ m = j u * j π ^ ((i : ℤ) - m) * j π ^ m
  rw [mul_assoc, ← zpow_natCast (j π) m, ← zpow_add₀ nz, sub_add_cancel,
    zpow_natCast (j π) i, zpow_natCast (j π) m, mul_comm (j u), ← map_pow j π i, ← map_mul, hu]
  exact left

theorem ValuationSubring.exists_algebraicIndependent_residue_of_le_trdeg
    {k : Type u} {K : Type v} [Field k] [Field K] (c : k →+* K) (O : ValuationSubring K)
    (hc : ∀ x : k, c x ∈ O) {d : ℕ} :
    let _ : Algebra k (IsLocalRing.ResidueField O) :=
      ((IsLocalRing.residue O).comp (c.codRestrict O.toSubring hc)).toAlgebra
    (d : Cardinal) ≤ Algebra.trdeg k (IsLocalRing.ResidueField O) →
      ∃ (g : Fin d → K) (hg : ∀ i, g i ∈ O),
        AlgebraicIndependent k (fun i => IsLocalRing.residue O ⟨g i, hg i⟩) := by
  intro alg bound
  obtain ⟨x, independent⟩ := Stacks.Abhyankar.exists_algebraicIndependent_fin bound
  obtain ⟨lift, section_eq⟩ := (residue_surjective (R := O)).hasRightInverse
  exact ⟨fun i => lift (x i), fun i => (lift (x i)).property,
    show AlgebraicIndependent k (residue O ∘ lift ∘ x) by
      rw [← Function.comp_assoc, section_eq.comp_eq_id, Function.id_comp]
      exact independent⟩

theorem ValuationSubring.eq_zero_of_valuation_eval2_lt_one
    {k : Type u} {K : Type v} [Field k] [Field K] (c : k →+* K) (O : ValuationSubring K)
    (hc : ∀ x : k, c x ∈ O) {d : ℕ} (g : Fin d → K) (hg : ∀ i, g i ∈ O)
    (hind :
      let : Algebra k (IsLocalRing.ResidueField O) :=
        ((IsLocalRing.residue O).comp (c.codRestrict O.toSubring hc)).toAlgebra
      AlgebraicIndependent k (fun i => IsLocalRing.residue O ⟨g i, hg i⟩))
    (Q : MvPolynomial (Fin d) k) (hQ : O.valuation (Q.eval₂ c g) < 1) : Q = 0 := by
  let : Algebra k (ResidueField O) :=
    ((residue O).comp (c.codRestrict O.toSubring hc)).toAlgebra
  let y : Fin d → O := fun i => ⟨g i, hg i⟩
  let z := Q.eval₂ (c.codRestrict O.toSubring hc) y
  have coe : algebraMap O K z = Q.eval₂ c g := by
    unfold z
    rw [MvPolynomial.eval₂_comp_left]
    rfl
  have h : residue O z = 0 := (residue_eq_zero_iff _).mpr
    ((O.valuation_lt_one_iff z).mpr (by change O.valuation (algebraMap O K z) < 1; rwa [coe]))
  unfold z at h
  rw [MvPolynomial.eval₂_comp_left] at h
  exact (algebraicIndependent_iff.mp hind) Q h

private theorem independentMonomials {F E ι : Type*} [Field F] [Field E] [Algebra F E]
    (x : ι → E) : AlgebraicIndependent F x ↔
      LinearIndependent F (fun m : ι →₀ ℕ => m.prod fun i n => x i ^ n) := by
  let B := MvPolynomial.basisMonomials ι F
  let φ := (MvPolynomial.aeval x : MvPolynomial ι F →ₐ[F] E).toLinearMap
  let v := fun m : ι →₀ ℕ => m.prod fun i n => x i ^ n
  have eq : φ ∘ B = v := by
    funext m
    simp only [φ, B, Function.comp_apply, AlgHom.toLinearMap_apply, MvPolynomial.coe_basisMonomials,
      MvPolynomial.aeval_monomial, map_one, one_mul, v]
  rw [algebraicIndependent_iff_injective_aeval]
  change Function.Injective φ ↔ LinearIndependent F v
  constructor
  · intro inj
    rw [← eq]
    exact B.linearIndependent.map' φ (LinearMap.ker_eq_bot.mpr inj)
  · intro lin
    have comparison : φ = B.constr F v := by
      apply B.ext
      intro m
      rw [Module.Basis.constr_basis]
      exact congrFun eq m
    rw [comparison]
    exact B.injective_constr_of_linearIndependent lin

theorem ValuationSubring.trdeg_residueField_le_trdeg
    {K L : Type*} [Field K] [Field L] [Algebra K L] (A : ValuationSubring L)
    [Algebra (IsLocalRing.ResidueField (A.comap (algebraMap K L))) (IsLocalRing.ResidueField A)]
    (hcompat : ∀ b : A.comap (algebraMap K L),
      algebraMap (IsLocalRing.ResidueField (A.comap (algebraMap K L))) (IsLocalRing.ResidueField A)
        (IsLocalRing.residue _ b) =
          IsLocalRing.residue A ⟨algebraMap K L (b : K),
            ValuationSubring.mem_comap.mp b.property⟩) :
    Algebra.trdeg (IsLocalRing.ResidueField (A.comap (algebraMap K L)))
        (IsLocalRing.ResidueField A) ≤ Algebra.trdeg K L := by
  classical
  let O := A.comap (algebraMap K L)
  obtain ⟨s, basis⟩ := exists_isTranscendenceBasis (ResidueField O) (ResidueField A)
  rw [← basis.cardinalMk_eq_trdeg]
  choose lift hl using fun i : s => residue_surjective (R := A) i.val
  have lin := (independentMonomials (F := ResidueField O) (fun i : s => i.val)).mp basis.1
  let y := fun i : s => (lift i : L)
  suffices AlgebraicIndependent K y from this.cardinalMk_le_trdeg
  apply (independentMonomials _).mpr
  apply O.linearIndependent_of_residue_relations
  intro T c rel
  let z (m : s →₀ ℕ) := m.prod fun i n => lift i ^ n
  let j := A.comapHom (algebraMap K L)
  have sum : ∑ m : T, j (c m) * z m.val = 0 := by
    apply A.subtype_injective
    rw [map_sum, map_zero]
    simp only [map_mul, z, map_finsuppProd, map_pow]
    simp only [Algebra.smul_def] at rel
    exact rel
  have h := congrArg (residue A) sum
  have res (m : s →₀ ℕ) : residue A (z m) = m.prod fun i n => i.val ^ n := by
    simp only [z, map_finsuppProd, map_pow, hl]
  have compat (b : O) : residue A (j b) =
      algebraMap (ResidueField O) (ResidueField A) (residue O b) := (hcompat b).symm
  simp only [map_sum, map_mul, res, compat, map_zero] at h
  exact Fintype.linearIndependent_iff.mp
    (lin.comp (fun i : T => i.val) Subtype.val_injective) (fun i => residue O (c i))
    (by simpa only [Function.comp_apply, Algebra.smul_def] using h)

open scoped nonZeroDivisors

/-- Lift the inclusion of the domain through a valuation ring over its local ring. -/
private theorem centeredMap {R : Type*} [CommRing R] [IsDomain R]
    (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K] (P : Ideal R) [P.IsPrime] :
    ∃ (V : ValuationSubring K) (j : R →+* V),
      (∀ x, (j x : K) = algebraMap R K x) ∧ (maximalIdeal V).comap j = P := by
  let D := Localization.AtPrime P
  have units : ∀ s : P.primeCompl, IsUnit (algebraMap R K s.val) := fun s =>
    isUnit_iff_ne_zero.mpr ((map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr
      fun eq => s.property (eq.symm ▸ P.zero_mem))
  let g : D →+* K := IsLocalization.lift units
  obtain ⟨V, mem, loc⟩ := exists_factor_valuationRing g
  let i : D →+* V := g.codRestrict V.toSubring mem
  have : IsLocalHom i := loc
  refine ⟨V, i.comp (algebraMap R D), fun x => IsLocalization.lift_eq (S := D) units x, ?_⟩
  rw [← Ideal.comap_comap, maximalIdeal_comap i]
  exact Ideal.ext (IsLocalization.AtPrime.to_map_mem_maximal_iff D P)

/-- Principalize the centre on one finite chart. The valuation ring supplies
the quotients of the generators, so there is no need to select a denominator
by comparing values in a value group. -/
private theorem heightOneChart {R : Type*} [CommRing R] [IsDomain R] [IsNoetherianRing R]
    (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K]
    (P : Ideal R) [P.IsPrime] (hp : P ≠ ⊥) :
    ∃ B : Subalgebra R K, B.FG ∧
      ∃ Q : Ideal B, Q.IsPrime ∧ Q.height = 1 ∧ Q.comap (algebraMap R B) = P := by
  classical
  obtain ⟨V, j, hj, centre⟩ := centeredMap K P
  obtain ⟨s, hs⟩ := (IsNoetherian.noetherian P : P.FG)
  have ne : s.Nonempty := by
    apply Finset.ne_empty_iff_nonempty.mp
    rintro rfl
    rw [Finset.coe_empty, Submodule.span_empty] at hs
    exact hp hs.symm
  obtain ⟨a, ha, divides⟩ := ValuationRing.exists_dvd_forall_of_finset s ne j
  choose q eq using fun i : s => divides i i.property
  let t := Finset.univ.image (fun i : s => (q i : K))
  let B := Algebra.adjoin R (t : Set K)
  have finite : B.FG := Subalgebra.fg_adjoin_finset t
  have : Algebra.FiniteType R B := (Subalgebra.fg_iff_finiteType _).mp finite
  have : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing R B
  let C : Subalgebra R K := { V.toSubring with
    algebraMap_mem' := fun r => (hj r) ▸ (j r).property }
  have sub : B ≤ C := by
    apply Algebra.adjoin_le
    intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    exact (q i).property
  let f := B.val.toRingHom.codRestrict V.toSubring (fun x => sub x.property)
  have comm : f.comp (algebraMap R B) = j := by
    apply RingHom.ext
    intro r
    exact Subtype.ext (hj r).symm
  let M := (maximalIdeal V).comap f
  have : M.IsPrime := Ideal.comap_isPrime (maximalIdeal V) f
  have contracted : M.comap (algebraMap R B) = P := by
    unfold M
    rw [Ideal.comap_comap, comm, centre]
  let I : Ideal B := Ideal.span {algebraMap R B a}
  have subM : I ≤ M := by
    apply (Ideal.span_singleton_le_iff_mem _).mpr
    change a ∈ M.comap (algebraMap R B)
    rw [contracted, ← hs]
    exact Ideal.subset_span ha
  have lower : P ≤ I.comap (algebraMap R B) := by
    rw [← hs]
    intro x hx
    have contains : (algebraMap R K).range ≤ B.toSubring := by
      rintro _ ⟨b, rfl⟩
      exact B.algebraMap_mem b
    have generators : ∀ y ∈ (s : Set R),
        ∃ w ∈ B.toSubring, algebraMap R K y = w * algebraMap R K a := by
      intro y hy
      let i : s := ⟨y, hy⟩
      refine ⟨q i, Algebra.subset_adjoin (Finset.mem_image_of_mem _ (Finset.mem_univ i)), ?_⟩
      rw [← hj, ← hj a, mul_comm]
      exact congrArg Subtype.val (eq i)
    obtain ⟨w, hw, hxw⟩ := Stacks.AffineBlowup.gen_cond_of_span B.toSubring contains
      (s : Set R) generators x hx
    change algebraMap R B x ∈ I
    rw [show algebraMap R B x = (⟨w, hw⟩ : B) * algebraMap R B a from Subtype.ext hxw]
    exact I.mul_mem_left _ (Ideal.subset_span rfl)
  obtain ⟨Q, hQ, le⟩ := Ideal.exists_minimalPrimes_le subM
  have : Q.IsPrime := hQ.1.1
  have over : Q.comap (algebraMap R B) = P :=
    le_antisymm ((Ideal.comap_mono le).trans contracted.le)
      (lower.trans (Ideal.comap_mono hQ.1.2))
  refine ⟨B, finite, Q, inferInstance, le_antisymm
    (Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes I Q hQ) ?_, over⟩
  apply Order.one_le_iff_ne_zero.mpr
  intro zero
  rw [Ideal.height_eq_zero_iff, IsDomain.minimalPrimes_eq_singleton_bot, Set.mem_singleton_iff]
    at zero
  obtain ⟨x, hx, nz⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hp
  rw [← over, zero] at hx
  exact nz ((map_eq_zero_iff _ (IsFractionRing.injective R K)).mp
    (congrArg (fun b : B => (b : K)) (show algebraMap R B x = 0 from hx)))

theorem Ideal.exists_valuationSubring_valuation_lt_one_iff_mem_of_finiteType
    (k : Type u) [Field k] {A : Type v} [CommRing A] [IsDomain A] [Algebra k A]
    [Algebra.FiniteType k A]
    (K : Type w) [Field K] [Algebra A K] [IsFractionRing A K] [Algebra k K] [IsScalarTower k A K]
    (p : Ideal A) [p.IsPrime] (hp : p ≠ ⊥) :
    ∃ (O : ValuationSubring K) (d : ℕ) (f : Fin d → K),
      O ≠ ⊤ ∧ (∀ a : A, algebraMap A K a ∈ O) ∧
      (∀ a : A, O.valuation (algebraMap A K a) < 1 ↔ a ∈ p) ∧
      ((d + 1 : ℕ) : WithBot ℕ∞) = ringKrullDim A ∧
      (∀ i, f i ∈ O) ∧
      ∀ Q : MvPolynomial (Fin d) k, O.valuation (MvPolynomial.aeval f Q) < 1 → Q = 0 := by
  classical
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  obtain ⟨B, finite, Q, prime, height, base⟩ := heightOneChart K p hp
  have : Algebra.FiniteType A B := (Subalgebra.fg_iff_finiteType _).mp finite
  have : IsScalarTower k A B :=
    IsScalarTower.of_algebraMap_eq fun x => Subtype.ext (IsScalarTower.algebraMap_apply k A K x)
  have : Algebra.FiniteType k B := Algebra.FiniteType.trans (S := A) inferInstance inferInstance
  have : IsDomain (B ⧸ Q) := Ideal.Quotient.isDomain Q
  have : FaithfulSMul A B := (faithfulSMul_iff_algebraMap_injective A B).mpr
    (fun _ _ h => IsFractionRing.injective A K (congrArg (fun b : B => (b : K)) h))
  have : Algebra.IsAlgebraic A K := IsLocalization.isAlgebraic K (nonZeroDivisors A)
  have : Algebra.IsAlgebraic A B := Algebra.IsAlgebraic.of_injective B.val Subtype.val_injective
  have same : ringKrullDim A = ringKrullDim B := by
    rw [Algebra.ringKrullDim_eq_toENat_trdeg_of_finiteType k A,
      Algebra.ringKrullDim_eq_toENat_trdeg_of_finiteType k B]
    have eq := lift_trdeg_add_eq k A B
    rw [trdeg_eq_zero (R := A) (A := B), Cardinal.lift_zero, add_zero] at eq
    exact congrArg (fun n : ℕ∞ => (n : WithBot ℕ∞))
      (by simpa only [Cardinal.toENat_lift] using congrArg Cardinal.toENat eq)
  obtain ⟨d, degree⟩ := Cardinal.lt_aleph0.mp
    (show Algebra.trdeg k (B ⧸ Q) < ℵ₀ from trdeg_lt_aleph0_of_finiteType)
  have : FaithfulSMul k (B ⧸ Q) :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr (algebraMap k (B ⧸ Q)).injective
  obtain ⟨s, basis⟩ := exists_isTranscendenceBasis k (B ⧸ Q)
  obtain ⟨e⟩ := Cardinal.mk_eq_nat_iff.mp (basis.cardinalMk_eq_trdeg.trans degree)
  let x : Fin d → B ⧸ Q := fun i => (e.symm i).val
  have indep : AlgebraicIndependent k x := basis.1.comp e.symm e.symm.injective
  choose y hy using fun i => Ideal.Quotient.mk_surjective (x i)
  obtain ⟨O, j, hj, centre⟩ := centeredMap K Q
  have small (b : B) : O.valuation (algebraMap B K b) < 1 ↔ b ∈ Q := by
    rw [← hj, ← O.valuation_lt_one_iff, ← centre]
    rfl
  refine ⟨O, d, fun i => algebraMap B K (y i), ?_, fun a => hj (algebraMap A B a) ▸
    (j (algebraMap A B a)).property, fun a => ?_, ?_, fun i => by
      exact (congrArg (fun z => z ∈ O) (hj (y i))).mp (j (y i)).property, ?_⟩
  · obtain ⟨a, ha, nz⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hp
    let b := algebraMap A B a
    have mem : j b ∈ maximalIdeal O := by
      change b ∈ (maximalIdeal O).comap j
      rw [centre]
      exact (show a ∈ Q.comap (algebraMap A B) from base.symm ▸ ha)
    refine O.ne_top_of_mem_nonunits (O.coe_mem_nonunits_iff.mpr mem) ?_
    rw [hj]
    exact (map_ne_zero_iff _ (IsFractionRing.injective A K)).mpr nz
  · exact (small (algebraMap A B a)).trans (show a ∈ Q.comap (algebraMap A B) ↔ a ∈ p by
      rw [base])
  · rw [same,
      Stacks.Spectrum.LocalDimensionFormula.ringKrullDim_eq_height_add_ringKrullDim_quotient k B Q,
      height, Algebra.ringKrullDim_eq_toENat_trdeg_of_finiteType k (B ⧸ Q), degree,
      Cardinal.toENat_nat, WithBot.coe_natCast, WithBot.coe_one, Nat.cast_succ, add_comm]
  · intro F hF
    have eval : algebraMap B K (MvPolynomial.aeval y F) =
        MvPolynomial.aeval (fun i => algebraMap B K (y i)) F :=
      MvPolynomial.comp_aeval_apply y (IsScalarTower.toAlgHom k B K) F
    rw [← eval] at hF
    have hmem := (small (MvPolynomial.aeval y F)).mp hF
    apply algebraicIndependent_iff.mp indep
    have lift : Ideal.Quotient.mkₐ k Q (MvPolynomial.aeval y F) = MvPolynomial.aeval x F := by
      rw [MvPolynomial.comp_aeval_apply]
      exact congrArg (fun z : Fin d → B ⧸ Q => MvPolynomial.aeval z F)
        (show Ideal.Quotient.mkₐ k Q ∘ y = x from funext hy)
    exact lift.symm.trans (Ideal.Quotient.eq_zero_iff_mem.mpr hmem)

theorem Ideal.height_eq_one_of_ne_bot_of_forall_aeval_mem_imp_eq_zero_of_ringKrullDim_eq
    (k : Type u) [Field k] {A : Type v} [CommRing A] [IsDomain A] [Algebra k A]
    [Algebra.FiniteType k A]
    (p : Ideal A) [p.IsPrime] (hp : p ≠ ⊥)
    (d : ℕ) (hd : ((d + 1 : ℕ) : WithBot ℕ∞) = ringKrullDim A)
    (f : Fin d → A) (hind : ∀ Q : MvPolynomial (Fin d) k, MvPolynomial.aeval f Q ∈ p → Q = 0) :
    p.height = 1 := by
  have independent : AlgebraicIndependent k (Ideal.Quotient.mkₐ k p ∘ f) := by
    refine algebraicIndependent_iff.mpr fun Q rel => hind Q ?_
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    exact (MvPolynomial.comp_aeval_apply f (Ideal.Quotient.mkₐ k p) Q).trans rel
  have lower := (OrderHomClass.mono Cardinal.toENat) independent.lift_cardinalMk_le_trdeg
  simp only [Cardinal.mk_fin, Cardinal.toENat_lift, Cardinal.toENat_nat] at lower
  have : IsDomain (A ⧸ p) := Ideal.Quotient.isDomain p
  rw [Stacks.Spectrum.LocalDimensionFormula.ringKrullDim_eq_height_add_ringKrullDim_quotient k A p,
    Algebra.ringKrullDim_eq_toENat_trdeg_of_finiteType k (A ⧸ p),
    add_comm (p.height : WithBot ℕ∞), Nat.cast_succ] at hd
  apply le_antisymm
  · suffices (p.height : WithBot ℕ∞) ≤ 1 from WithBot.coe_le_coe.mp this
    apply (ENat.WithBot.add_le_add_natCast_left_iff (c := d)).mp
    rw [hd]
    exact add_le_add (by exact_mod_cast lower) le_rfl
  · apply Order.one_le_iff_ne_zero.mpr
    intro eq
    rw [Ideal.height_eq_zero_iff, IsDomain.minimalPrimes_eq_singleton_bot,
      Set.mem_singleton_iff] at eq
    exact hp eq

theorem ValuationSubring.le_trdeg_residueField_comap_of_le_trdeg_residueField
    {k K L : Type u} [Field k] [Field K] [Field L] [Algebra k K] [Algebra K L] [Algebra k L]
    [IsScalarTower k K L]
    (A : ValuationSubring L) (hk : ∀ x : k, algebraMap k L x ∈ A)
    (nK nL : ℕ) (hK : Algebra.trdeg k K = nK) (hL : Algebra.trdeg k L = nL)
    (hA : let : Algebra k (IsLocalRing.ResidueField A) :=
        ((IsLocalRing.residue A).comp ((algebraMap k L).codRestrict A.toSubring hk)).toAlgebra
      ((nL - 1 : ℕ) : Cardinal) ≤ Algebra.trdeg k (IsLocalRing.ResidueField A)) :
    let O : ValuationSubring K := A.comap (algebraMap K L)
    let hkO : ∀ x : k, algebraMap k K x ∈ O := fun x => by
      rw [ValuationSubring.mem_comap, ← IsScalarTower.algebraMap_apply]
      exact hk x
    let : Algebra k (IsLocalRing.ResidueField O) :=
      ((IsLocalRing.residue O).comp ((algebraMap k K).codRestrict O.toSubring hkO)).toAlgebra
    ((nK - 1 : ℕ) : Cardinal) ≤ Algebra.trdeg k (IsLocalRing.ResidueField O) := by
  intro O hkO iO
  let f := A.comapHom (algebraMap K L)
  have : IsLocalHom f := A.isLocalHom_comapHom _
  let : Algebra (ResidueField O) (ResidueField A) := (ResidueField.map f).toAlgebra
  let : Algebra k (ResidueField A) :=
    ((residue A).comp ((algebraMap k L).codRestrict A.toSubring hk)).toAlgebra
  have : IsScalarTower k (ResidueField O) (ResidueField A) := by
    refine IsScalarTower.of_algebraMap_eq fun x => ?_
    exact (congrArg (residue A) (show (⟨algebraMap k L x, hk x⟩ : A) =
        f ⟨algebraMap k K x, hkO x⟩ from
      Subtype.ext (IsScalarTower.algebraMap_apply k K L x))).trans
        (ResidueField.map_residue f _).symm
  have relative := ValuationSubring.trdeg_residueField_le_trdeg (K := K) A
    (fun b => ResidueField.map_residue f b)
  have total : (nK : Cardinal) + Algebra.trdeg K L ≤ nL := by
    rw [← hK, ← hL]
    exact trdeg_add_le
  have bound : ((nL - 1 : ℕ) : Cardinal) ≤
      Algebra.trdeg k (ResidueField O) + Algebra.trdeg K L := by
    refine le_trans ?_ (add_le_add le_rfl relative)
    rw [trdeg_add_eq k (ResidueField O)]
    exact hA
  by_contra! small
  obtain ⟨m, hm⟩ := Cardinal.lt_aleph0.mp (small.trans Cardinal.natCast_lt_aleph0)
  obtain ⟨r, hr⟩ := Cardinal.lt_aleph0.mp (((self_le_add_left _ _).trans total).trans_lt
    Cardinal.natCast_lt_aleph0)
  rw [hm, hr, ← Nat.cast_add, Nat.cast_le] at bound
  rw [hr, ← Nat.cast_add, Nat.cast_le] at total
  rw [hm, Nat.cast_lt] at small
  omega

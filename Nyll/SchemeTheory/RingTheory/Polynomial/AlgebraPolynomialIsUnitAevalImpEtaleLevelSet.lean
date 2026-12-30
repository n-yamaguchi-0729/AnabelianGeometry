/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.RingTheory.TensorProduct.Maps
public import Nyll.SchemeTheory.RingTheory.LinearAlgebra.AlgebraLevelSetFiniteFreeFinrank
public import Mathlib.RingTheory.TensorProduct.Basic
public import Mathlib.RingTheory.TensorProduct.Quotient
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.Ideal.Over
public import Mathlib.FieldTheory.PurelyInseparable.Basic
public import Mathlib.FieldTheory.SeparableClosure
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.RingTheory.Kaehler.TensorProduct
public import Mathlib.RingTheory.Kaehler.Basic
public import Mathlib.RingTheory.Unramified.Field
public import Mathlib.RingTheory.Unramified.Basic
public import Mathlib.RingTheory.Smooth.Fiber
public import Mathlib.RingTheory.Etale.Basic
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
public import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
public import Mathlib.RingTheory.LocalRing.Module
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import Mathlib.RingTheory.FinitePresentation
public import Mathlib.RingTheory.FiniteStability
public import Mathlib.RingTheory.FiniteType
public import Mathlib.RingTheory.Finiteness.Basic
public import Mathlib.RingTheory.Finiteness.Defs
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Mathlib.RingTheory.IsTensorProduct
public import Mathlib.RingTheory.Localization.BaseChange
public import Mathlib.Algebra.Module.LocalizedModule.Basic
public import Mathlib.RingTheory.Localization.Defs
public import Mathlib.FieldTheory.RatFunc.Basic
public import Mathlib.Algebra.Polynomial.Lifts
public import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.RingTheory.Trace.Basic
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.Tactic.Choose
import StacksFrontier.RingTheory.Etale.GenericFiniteEtale
import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation

/-!
# Étale level sets over a local ring

Work on the closed fibre over the residue field. The generic fibre over
the polynomial ring is a finite field extension whose trace at one is
nonzero. The Stacks generic unramified locus therefore supplies a nonzero
polynomial on the base. Lift any representative and use Nakayama on each
finite free level set to test étaleness on its closed fibre.
-/

@[expose] public section

section ProofImplementation

namespace AlgebraicCurves.Foundations.Polynomial.Proofs
namespace Algebra_exists_polynomial_isUnit_aeval_imp_etale_levelSet

universe u

open scoped TensorProduct
open _root_.Polynomial

namespace NoncritCore

open Algebra_levelSet_finite_free_finrank_of_flat_polynomial.U4b (levelSetEquiv)

section Sep

theorem isSeparable_of_natCast_finrank_ne_zero (F E : Type u) [Field F] [Field E] [Algebra F E]
    [FiniteDimensional F E] (h : (Module.finrank F E : F) ≠ 0) : Algebra.IsSeparable F E := by
  by_contra inseparable
  have trace := Algebra.trace_algebraMap (R := F) (S := E) 1
  rw [Algebra.trace_eq_zero_of_not_isSeparable inseparable, LinearMap.zero_apply,
    nsmul_eq_mul, mul_one] at trace
  exact h trace.symm

end Sep

section Core

/-- The polynomial-ring algebra structure that sends the variable to the chosen element. -/
noncomputable abbrev algOfElt (R S : Type u) [CommRing R] [CommRing S] [Algebra R S] (s : S) :
    Algebra R[X] S := (Polynomial.aeval s : R[X] →ₐ[R] S).toRingHom.toAlgebra

theorem isScalarTower_algOfElt (R S : Type u) [CommRing R] [CommRing S] [Algebra R S] (s : S) :
    let : Algebra R[X] S := algOfElt R S s; IsScalarTower R R[X] S :=
  let : Algebra R[X] S := algOfElt R S s
  IsScalarTower.of_algebraMap_eq fun r => ((aeval s : R[X] →ₐ[R] S).commutes r).symm

theorem algebraMap_algOfElt_X (R S : Type u) [CommRing R] [CommRing S] [Algebra R S] (s : S) :
    let : Algebra R[X] S := algOfElt R S s; algebraMap R[X] S X = s := by
  exact aeval_X s

section Omega
attribute [local instance] Algebra.TensorProduct.rightAlgebra

/-- The base-change equivalence for the module of Kähler differentials. -/
noncomputable def omegaEquiv (P : Type u) [CommRing P] (A : Type u) [CommRing A] [Algebra P A]
    (S : Type u) [CommRing S] [Algebra P S] :
    S ⊗[P] Ω[A⁄P] ≃ₗ[S] Ω[(S ⊗[P] A)⁄S] :=
  (KaehlerDifferential.isBaseChange P S A (S ⊗[P] A)).equiv

end Omega

theorem subsingleton_tensor_of_smul_eq_zero {P : Type u} [CommRing P] {T : Type u} [Field T]
  [Algebra P T]
    {N : Type u} [AddCommGroup N] [Module P N] (q : P) (hq : algebraMap P T q ≠ 0)
    (hN : ∀ y : N, q • y = 0) : Subsingleton (T ⊗[P] N) := by
  have vanishes (t : T) (x : N) : t ⊗ₜ[P] x = 0 := by
    refine (smul_eq_zero.mp (show algebraMap P T q • (t ⊗ₜ[P] x) = 0 from ?_)).resolve_left hq
    rw [TensorProduct.smul_tmul', smul_eq_mul, ← Algebra.smul_def, TensorProduct.smul_tmul,
      hN, TensorProduct.tmul_zero]
  have all (z : T ⊗[P] N) : z = 0 := by
    induction z using TensorProduct.inductionOn with
    | tmul t x => exact vanishes t x
    | add x y hx hy => rw [hx, hy, zero_add]
  exact ⟨fun x y => (all x).trans (all y).symm⟩

theorem subsingleton_tensor_kaehler_of_isDomain (P : Type u) [CommRing P] (A : Type u) [CommRing A]
    [Algebra P A] (K : Type u) [Field K] [Algebra P K]
    [IsDomain (K ⊗[P] A)] [Module.Finite K (K ⊗[P] A)]
    (h : (Module.finrank K (K ⊗[P] A) : K) ≠ 0) : Subsingleton (K ⊗[P] Ω[A⁄P]) := by
  let B := K ⊗[P] A
  have : Algebra.IsIntegral K B := Algebra.IsIntegral.of_finite _ _
  let : Field B := (isField_of_isIntegral_of_isField' (Field.toIsField K) : IsField B).toField
  have : Algebra.IsSeparable K B := isSeparable_of_natCast_finrank_ne_zero K B h
  have unramified := Algebra.FormallyUnramified.of_isSeparable K B
  have : Subsingleton Ω[B⁄K] := (Algebra.formallyUnramified_iff K B).mp unramified
  exact (omegaEquiv P A K).toEquiv.subsingleton

theorem exists_ne_zero_smul_baseChange_eq_zero (P : Type u) [CommRing P] (A : Type u) [CommRing A]
    [Algebra P A] (M : Type u) [AddCommGroup M] [Module P M] [Module A M] [IsScalarTower P A M]
    [Module.Finite A M]
    (Pk : Type u) [CommRing Pk] [IsDomain Pk] [Algebra P Pk] (K : Type u) [Field K] [Algebra Pk K]
    [IsFractionRing Pk K] [Algebra P K] [IsScalarTower P Pk K] [Subsingleton (K ⊗[P] M)] :
    ∃ D : Pk, D ≠ 0 ∧ ∀ y : Pk ⊗[P] M, D • y = 0 := by
  classical
  let B := Pk ⊗[P] M
  have : Subsingleton (K ⊗[Pk] B) :=
    (TensorProduct.AlgebraTensorModule.cancelBaseChange P Pk K K M).toEquiv.subsingleton
  obtain ⟨G, gen⟩ := Module.Finite.fg_top (R := A) (M := M)
  have clearDenominator (i : G) : ∃ t : nonZeroDivisors Pk, t.val • ((1 : Pk) ⊗ₜ[P] i.val) = 0 := by
    exact (IsLocalizedModule.eq_zero_iff (nonZeroDivisors Pk)
      (TensorProduct.mk Pk K B 1) (m := (1 : Pk) ⊗ₜ[P] i.val)).mp (Subsingleton.elim _ _)
  choose q kill using clearDenominator
  let D := ∏ i : G, (q i).val
  have nonzero : D ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => nonZeroDivisors.ne_zero (q i).property
  have base (r : Pk) (i : G) : D • (r ⊗ₜ[P] i.val) = 0 := by
    obtain ⟨a, eq⟩ := Finset.dvd_prod_of_mem (fun i : G => (q i).val) (Finset.mem_univ i)
    have pure : r ⊗ₜ[P] i.val = r • ((1 : Pk) ⊗ₜ[P] i.val) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    change (∏ i : G, (q i).val) • _ = _
    rw [eq, pure, smul_comm, mul_comm, mul_smul, kill, smul_zero, smul_zero]
  refine ⟨D, nonzero, fun z => ?_⟩
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => rw [smul_add, hx, hy, zero_add]
  | tmul r x =>
    have hx : x ∈ Submodule.span A (Set.range (fun i : G => i.val)) := by
      erw [Subtype.range_coe, gen]
      exact Submodule.mem_top
    obtain ⟨b, hb⟩ := (Submodule.mem_span_range_iff_exists_fun A).mp hx
    rw [← hb, TensorProduct.tmul_sum, Finset.smul_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    let φ := (DistribSMul.toLinearMap A M (b i)).restrictScalars P
    have eval : (φ.baseChange Pk) (r ⊗ₜ[P] i.val) = r ⊗ₜ[P] (b i • i.val) := by
      rw [LinearMap.baseChange_tmul]
      rfl
    rw [← eval, ← map_smul, base, map_zero]

private theorem etale_of_vanishing (S T : Type u) [CommRing S] [IsLocalRing S] [CommRing T]
    [Algebra S T] [Module.Finite S T] [Module.Free S T]
    [Subsingleton (IsLocalRing.ResidueField S ⊗[S] Ω[T⁄S])] : Algebra.Etale S T := by
  have : Module.FinitePresentation S T := Module.finitePresentation_of_projective S T
  have : Algebra.FinitePresentation S T := Algebra.FinitePresentation.of_finitePresentation S T
  have : Module.Finite S Ω[T⁄S] := Module.Finite.trans T _
  have : Algebra.FormallyUnramified S T := (Algebra.formallyUnramified_iff S T).mpr
    ((IsLocalRing.subsingleton_tensorProduct (R := S)).mp inferInstance)
  exact Algebra.Etale.of_formallyUnramified_of_flat

theorem etale_baseChange_of_subsingleton (P : Type u) [CommRing P] (A : Type u) [CommRing A]
    [Algebra P A] [Algebra.FinitePresentation P A]
    (S : Type u) [CommRing S] [IsLocalRing S] [Algebra P S]
    [Module.Finite S (S ⊗[P] A)] [Module.Free S (S ⊗[P] A)]
    (h : Subsingleton (IsLocalRing.ResidueField S ⊗[S] (S ⊗[P] Ω[A⁄P]))) :
    Algebra.Etale S (S ⊗[P] A) := by
  have : Subsingleton (IsLocalRing.ResidueField S ⊗[S] Ω[(S ⊗[P] A)⁄S]) :=
    (TensorProduct.congr (LinearEquiv.refl S (IsLocalRing.ResidueField S))
      (omegaEquiv P A S)).symm.toEquiv.subsingleton
  exact etale_of_vanishing S (S ⊗[P] A)

private theorem unramified_fibre {P B : Type u} [CommRing P] [CommRing B] [Algebra P B]
    {f : B} [Algebra.FormallyUnramified P (Localization.Away f)]
    (T : Type u) [Field T] [Algebra P T]
    (hu : IsUnit (Algebra.TensorProduct.includeRight (R := P) (A := T) f)) :
    Algebra.FormallyUnramified T (T ⊗[P] B) := by
  let right : B →ₐ[P] T ⊗[P] B := Algebra.TensorProduct.includeRight
  have unit (x : Submonoid.powers f) : IsUnit (right x) := by
    obtain ⟨i, eq⟩ := x.property
    rw [← eq, map_pow]
    exact hu.pow i
  let extend : Localization.Away f →ₐ[P] T ⊗[P] B := IsLocalization.liftAlgHom unit
  let π : T ⊗[P] Localization.Away f →ₐ[T] T ⊗[P] B :=
    Algebra.TensorProduct.lift (Algebra.ofId T _) extend (fun _ _ => Commute.all _ _)
  apply Algebra.FormallyUnramified.of_surjective π
  intro x
  induction x using TensorProduct.inductionOn with
  | add x y hx hy =>
    obtain ⟨a, rfl⟩ := hx
    obtain ⟨b, rfl⟩ := hy
    exact ⟨a + b, map_add π a b⟩
  | tmul t b =>
    refine ⟨t ⊗ₜ[P] algebraMap B (Localization.Away f) b, ?_⟩
    have lifted : extend (algebraMap B (Localization.Away f) b) = right b :=
      IsLocalization.lift_eq unit b
    unfold π
    rw [Algebra.TensorProduct.lift_tmul, lifted]
    change (t ⊗ₜ[P] (1 : B)) * ((1 : T) ⊗ₜ[P] b) = _
    rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]

attribute [local instance] Algebra.TensorProduct.rightAlgebra in
private theorem generic_open (P B K : Type u) [CommRing P] [IsDomain P] [CommRing B]
    [IsDomain B] [Algebra P B] [Algebra.FiniteType P B] [Field K] [Algebra P K]
    [IsFractionRing P K] [Module.Finite K (K ⊗[P] B)]
    (rank : (Module.finrank K (K ⊗[P] B) : K) ≠ 0) :
    ∃ r : P, r ≠ 0 ∧ ∀ (T : Type u) [Field T] [Algebra P T],
      IsUnit (algebraMap P T r) → Algebra.FormallyUnramified T (T ⊗[P] B) := by
  classical
  let E := K ⊗[P] B
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := K)
    (Nat.pos_of_ne_zero (fun h => rank (by rw [h, Nat.cast_zero])))
  let W := Algebra.algebraMapSubmonoid B (nonZeroDivisors P)
  have loc : IsLocalization W E := IsLocalization.tensorRight K (nonZeroDivisors P)
  have regular : W ≤ nonZeroDivisors B := by
    apply le_nonZeroDivisors_of_noZeroDivisors
    intro bad
    have := IsLocalization.uniqueOfZeroMem (S := E) bad
    exact not_subsingleton E inferInstance
  have : IsDomain E := IsLocalization.isDomain_of_le_nonZeroDivisors E regular
  have : FaithfulSMul B E := (faithfulSMul_iff_algebraMap_injective _ _).mpr
    (IsLocalization.injective E regular)
  have : Algebra.IsIntegral K E := Algebra.IsIntegral.of_finite K E
  let : Field E := (isField_of_isIntegral_of_isField' (Field.toIsField K) : IsField E).toField
  have : IsFractionRing B E := by
    apply IsFractionRing.of_field
    intro z
    obtain ⟨⟨x, s⟩, eq⟩ := IsLocalization.surj W z
    exact ⟨x, s.val, (eq_div_iff (IsLocalization.map_units E s).ne_zero).mpr eq⟩
  have : Algebra.IsSeparable K E := isSeparable_of_natCast_finrank_ne_zero K E rank
  have : Algebra.IsAlgebraic P B :=
    Stacks.GenericFiniteEtale.isAlgebraic_of_isAlgebraic_fractionRing (R := P) (B := B) K E
  obtain ⟨f, nonzero, unramified⟩ :=
    Stacks.GenericFiniteEtale.exists_formallyUnramified_away (R := P) (B := B) K E
  obtain ⟨r, hr, divides⟩ :=
    Stacks.GenericFiniteEtale.exists_dvd_algebraMap (R := P) nonzero
  refine ⟨r, hr, ?_⟩
  intro T _ _ unit
  apply unramified_fibre (P := P) (B := B) (f := f) T
  let right : B →ₐ[P] T ⊗[P] B := Algebra.TensorProduct.includeRight
  apply isUnit_of_dvd_unit (map_dvd right divides)
  rw [right.commutes, IsScalarTower.algebraMap_apply P T (T ⊗[P] B)]
  exact unit.map (algebraMap T (T ⊗[P] B))

private noncomputable def fibre_compare (R k A T : Type u) [CommRing R] [Field k] [CommRing A]
    [Field T] [Algebra R k] [Algebra R A] [Algebra R T] [Algebra k T] [IsScalarTower R k T]
    [Algebra k[X] (k ⊗[R] A)] [IsScalarTower k k[X] (k ⊗[R] A)]
    [Algebra k[X] T] [IsScalarTower k k[X] T] (f : A) (t : T)
    (hf : algebraMap k[X] (k ⊗[R] A) X = (1 : k) ⊗ₜ[R] f)
    (ht : algebraMap k[X] T X = t) :
    (T ⊗[R] A ⧸ Ideal.span {(1 : T) ⊗ₜ[R] f - t ⊗ₜ[R] (1 : A)}) ≃ₐ[T]
      T ⊗[k[X]] (k ⊗[R] A) := by
  let e := Algebra.TensorProduct.cancelBaseChange R k T T A
  let J := Ideal.span {(1 : T) ⊗ₜ[k] ((1 : k) ⊗ₜ[R] f) - t ⊗ₜ[k] (1 : k ⊗[R] A)}
  have rel : Ideal.span {(1 : T) ⊗ₜ[R] f - t ⊗ₜ[R] (1 : A)} = J.map e := by
    have he (x : T) (a : A) :
        (e : _ →+* _) (x ⊗ₜ[k] ((1 : k) ⊗ₜ[R] a)) = x ⊗ₜ[R] a := by
      change e (x ⊗ₜ[k] ((1 : k) ⊗ₜ[R] a)) = _
      simp only [e, Algebra.TensorProduct.cancelBaseChange_tmul, one_smul]
    simp only [J, Ideal.map_span, Set.image_singleton, map_sub, Algebra.TensorProduct.one_def, he]
  exact (Ideal.quotientEquivAlg _ _ e rel).symm.trans
    (levelSetEquiv k (k ⊗[R] A) T _ _ hf ht)

attribute [local instance 2000] Algebra.toModule Algebra.toSMul in
private noncomputable def reduce_fibre (R A S : Type u) [CommRing R] [CommRing A] [CommRing S]
    [Algebra R A] [Algebra R S] [IsLocalRing S] (f : A) (s : S) :
    let κ := IsLocalRing.ResidueField S
    let : Algebra R κ := ((IsLocalRing.residue S).comp (algebraMap R S)).toAlgebra
    κ ⊗[S] (S ⊗[R] A ⧸ Ideal.span {(1 : S) ⊗ₜ[R] f - s ⊗ₜ[R] (1 : A)}) ≃ₐ[κ]
      (κ ⊗[R] A ⧸ Ideal.span {(1 : κ) ⊗ₜ[R] f - IsLocalRing.residue S s ⊗ₜ[R] (1 : A)}) := by
  intro κ inst
  have : IsScalarTower R S κ := IsScalarTower.of_algebraMap_eq fun _ => rfl
  refine (Algebra.tensorQuotientTensorEquiv κ
    ((1 : S) ⊗ₜ[R] f - s ⊗ₜ[R] (1 : A))).trans (Ideal.quotientEquivAlgOfEq κ ?_)
  rw [map_sub]
  change Ideal.span {IsLocalRing.residue S 1 ⊗ₜ[R] f -
    IsLocalRing.residue S s ⊗ₜ[R] (1 : A)} = _
  rw [map_one]

theorem core (R : Type u) [CommRing R] [IsLocalRing R]
    (A : Type u) [CommRing A] [Algebra R A] [Algebra.FinitePresentation R A]
    [IsDomain (IsLocalRing.ResidueField R ⊗[R] A)]
    (f : A) (m : ℕ) (hm : IsUnit (m : R))
    (hls : ∀ (S : Type u) [CommRing S] [Algebra R S] [IsLocalRing S] (s : S),
        Module.Finite S (S ⊗[R] A ⧸ Ideal.span {(1 : S) ⊗ₜ[R] f - s ⊗ₜ[R] (1 : A)}) ∧
        Module.Free S (S ⊗[R] A ⧸ Ideal.span {(1 : S) ⊗ₜ[R] f - s ⊗ₜ[R] (1 : A)}) ∧
        Module.finrank S (S ⊗[R] A ⧸ Ideal.span {(1 : S) ⊗ₜ[R] f - s ⊗ₜ[R] (1 : A)}) = m) :
    ∃ D : Polynomial R, (∃ i, IsUnit (D.coeff i)) ∧
      ∀ (S : Type u) [CommRing S] [Algebra R S] [IsLocalRing S] [IsLocalHom (algebraMap R S)] (s :
        S),
        IsUnit (Polynomial.aeval s D) →
        Algebra.Etale S (S ⊗[R] A ⧸ Ideal.span {(1 : S) ⊗ₜ[R] f - s ⊗ₜ[R] (1 : A)}) := by
  classical
  let k := IsLocalRing.ResidueField R
  let B := k ⊗[R] A
  let y := (1 : k) ⊗ₜ[R] f
  let : Algebra k[X] B := algOfElt k B y
  have : IsScalarTower k k[X] B := isScalarTower_algOfElt k B y
  have hy : algebraMap k[X] B X = y := algebraMap_algOfElt_X k B y
  have : Algebra.FiniteType k[X] B := Algebra.FiniteType.of_restrictScalars_finiteType k k[X] B
  let K := RatFunc k
  let t := algebraMap k[X] K X
  let e := fibre_compare R k A K f t hy rfl
  obtain ⟨finite, free, rank⟩ := hls K t
  have : Module.Finite K (K ⊗[k[X]] B) := Module.Finite.equiv e.toLinearEquiv
  have good : (Module.finrank K (K ⊗[k[X]] B) : K) ≠ 0 := by
    rw [← e.toLinearEquiv.finrank_eq, rank, ← map_natCast (algebraMap R K)]
    exact (hm.map (algebraMap R K)).ne_zero
  obtain ⟨r, hr, openSet⟩ := generic_open k[X] B K good
  obtain ⟨D, hD⟩ := Polynomial.map_surjective (IsLocalRing.residue R)
    IsLocalRing.residue_surjective r
  refine ⟨D, ⟨r.natDegree, ?_⟩, ?_⟩
  · apply (IsLocalRing.residue_ne_zero_iff_isUnit _).mp
    rw [← Polynomial.coeff_map, hD, Polynomial.coeff_natDegree]
    exact Polynomial.leadingCoeff_ne_zero.mpr hr
  intro S _ _ _ _ s unit
  let κ := IsLocalRing.ResidueField S
  let ρ : k →+* κ := IsLocalRing.ResidueField.map (algebraMap R S)
  let : Algebra k κ := ρ.toAlgebra
  let : Algebra R κ := ((IsLocalRing.residue S).comp (algebraMap R S)).toAlgebra
  have : IsScalarTower R k κ := IsScalarTower.of_algebraMap_eq fun a =>
    (IsLocalRing.ResidueField.map_residue (algebraMap R S) a).symm
  let z := IsLocalRing.residue S s
  let : Algebra k[X] κ := algOfElt k κ z
  have : IsScalarTower k k[X] κ := isScalarTower_algOfElt k κ z
  have invert : IsUnit (algebraMap k[X] κ r) := by
    rw [← hD]
    change IsUnit (Polynomial.eval₂ ρ z (D.map (IsLocalRing.residue R)))
    rw [Polynomial.eval₂_map]
    have value := unit.map (IsLocalRing.residue S)
    rw [Polynomial.aeval_def, Polynomial.hom_eval₂] at value
    exact value
  let Q := S ⊗[R] A ⧸ Ideal.span {(1 : S) ⊗ₜ[R] f - s ⊗ₜ[R] (1 : A)}
  obtain ⟨finiteQ, freeQ, _⟩ := hls S s
  let compare := (reduce_fibre R A S f s).trans
    (fibre_compare R k A κ f z hy (algebraMap_algOfElt_X k κ z))
  have : Algebra.FormallyUnramified κ (κ ⊗[k[X]] B) := openSet κ invert
  have : Algebra.FormallyUnramified κ (κ ⊗[S] Q) :=
    Algebra.FormallyUnramified.of_equiv compare.symm
  have : Subsingleton (κ ⊗[S] Ω[Q⁄S]) := (omegaEquiv S Q κ).toEquiv.subsingleton
  exact etale_of_vanishing S Q

end Core

end NoncritCore

theorem _root_.Algebra.exists_polynomial_isUnit_aeval_imp_etale_levelSet
    (R : Type u) [CommRing R] [IsLocalRing R]
    (A : Type u) [CommRing A] [Algebra R A] [Algebra.FinitePresentation R A]
    [IsDomain (IsLocalRing.ResidueField R ⊗[R] A)]
    (f : A) (m : ℕ) (hm : IsUnit (m : R))
    (hls : ∀ (S : Type u) [CommRing S] [Algebra R S] [IsLocalRing S] (s : S),
        Module.Finite S (S ⊗[R] A ⧸ Ideal.span {(1 : S) ⊗ₜ[R] f - s ⊗ₜ[R] (1 : A)}) ∧
        Module.Free S (S ⊗[R] A ⧸ Ideal.span {(1 : S) ⊗ₜ[R] f - s ⊗ₜ[R] (1 : A)}) ∧
        Module.finrank S (S ⊗[R] A ⧸ Ideal.span {(1 : S) ⊗ₜ[R] f - s ⊗ₜ[R] (1 : A)}) = m) :
    ∃ D : Polynomial R, (∃ i, IsUnit (D.coeff i)) ∧
      ∀ (S : Type u) [CommRing S] [Algebra R S] [IsLocalRing S] [IsLocalHom (algebraMap R S)] (s :
        S),
        IsUnit (Polynomial.aeval s D) →
        Algebra.Etale S (S ⊗[R] A ⧸ Ideal.span {(1 : S) ⊗ₜ[R] f - s ⊗ₜ[R] (1 : A)}) :=
  NoncritCore.core R A f m hm hls
end Algebra_exists_polynomial_isUnit_aeval_imp_etale_levelSet
end AlgebraicCurves.Foundations.Polynomial.Proofs
end ProofImplementation

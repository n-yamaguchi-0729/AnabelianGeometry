/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.FieldTheory.Galois.IsGaloisGroup
public import Mathlib.FieldTheory.Normal.Closure
public import Mathlib.FieldTheory.PrimitiveElement
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.DiscreteValuationRing.TFAE
public import Mathlib.RingTheory.Etale.Field
public import Mathlib.RingTheory.Etale.StandardEtale
public import Mathlib.RingTheory.Finiteness.Quotient
public import Mathlib.RingTheory.Ideal.GoingDown
public import Mathlib.RingTheory.Polynomial.IrreducibleRing
public import Mathlib.RingTheory.RamificationInertia.Ramification
public import Mathlib.RingTheory.Unramified.Dedekind
public import Mathlib.RingTheory.Valuation.ValuationSubring
public import Mathlib.Tactic.Push
public import Mathlib.Tactic.Ring
public import Mathlib.Algebra.Polynomial.Lifts
public import Mathlib.FieldTheory.SeparableClosure
public import Mathlib.NumberTheory.RamificationInertia.Galois
public import Mathlib.NumberTheory.RamificationInertia.Ramification
public import Mathlib.RingTheory.Ideal.Quotient.Basic
public import Mathlib.RingTheory.Ideal.GoingUp
public import Mathlib.RingTheory.LocalRing.RingHom.Basic
public import Mathlib.Algebra.Polynomial.Eval.Irreducible
public import Mathlib.RingTheory.Invariant.Galois
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import StacksFrontier.RingTheory.AdjoinRoot.LocalRing
import StacksFrontier.RingTheory.DiscreteValuationRing.Unramified
import StacksFrontier.RingTheory.Etale.ResidueFieldColimit
import Mathlib.FieldTheory.Galois.GaloisClosure
import Nyll.ValuedFieldTheory.Ramification.HilbertRamification.FiniteInertiaCardinality
import StacksFrontier.RingTheory.FaithfullyFlatFractionUnit

/-!
# Inertia and unramified extensions of discrete valuation rings

We use the inseparable residue degree to measure inertia, construct a common
Galois field from all geometric points, and descend local units along flat maps.
-/

@[expose] public section

open scoped Pointwise

theorem _root_.Ideal.mem_inertia_iff_smul_valuationSubring_eq_and_forall_smul_sub_mem_nonunits
    {B : Type*} [CommRing B] {F : Type*} [Field F] {G : Type*} [Group G]
    [MulSemiringAction G B] [MulSemiringAction G F]
    (ρ : B →+* F) (hρ : ∀ (g : G) (b : B), g • ρ b = ρ (g • b))
    (𝔶 : Ideal B) (P : ValuationSubring F)
    (hP : ∀ b : B, ρ b ∈ P) (hPy : ∀ b : B, ρ b ∈ P.nonunits ↔ b ∈ 𝔶)
    (huniq : ∀ P' : ValuationSubring F,
      (∀ b : B, ρ b ∈ P') → (∀ b : B, ρ b ∈ P'.nonunits ↔ b ∈ 𝔶) → P' = P)
    (hres : ∀ e : ↥P, ∃ b : B, (e : F) - ρ b ∈ P.nonunits)
    (g : G) :
    g ∈ 𝔶.inertia G ↔ (g • P = P ∧ ∀ e : ↥P, g • (e : F) - e ∈ P.nonunits) := by
  have transport (x : F) : x ∈ (g • P).nonunits ↔ g⁻¹ • x ∈ P.nonunits := by
    simp only [ValuationSubring.mem_nonunits_iff_or,
      ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem, smul_inv'', smul_eq_zero_iff_eq]
  refine ⟨fun hg => ?_, fun h b => ?_⟩
  · have residue (b : B) :
        Ideal.Quotient.mk 𝔶 (g⁻¹ • b) = Ideal.Quotient.mk 𝔶 b :=
      Ideal.Quotient.eq.mpr ((𝔶.inertia G).inv_mem hg b)
    have stable : g • P = P := by
      refine huniq _ (fun b => ?_) (fun b => ?_)
      · exact ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem.mpr
          ((hρ g⁻¹ b).symm ▸ hP (g⁻¹ • b))
      · rw [transport, hρ, hPy, ← Ideal.Quotient.eq_zero_iff_mem, residue,
          Ideal.Quotient.eq_zero_iff_mem]
    refine ⟨stable, fun e => ?_⟩
    obtain ⟨b, approx⟩ := hres e
    have shifted : g • ((e : F) - ρ b) ∈ P.nonunits := by
      rw [stable] at transport
      exact (transport _).mpr (by rw [inv_smul_smul]; exact approx)
    have fixed := (hPy _).mpr (show g • b - b ∈ 𝔶 from hg b)
    rw [map_sub, ← hρ] at fixed
    have delta := P.nonunits.sub_mem (P.nonunits.add_mem shifted fixed) approx
    rw [smul_sub, sub_add_sub_cancel, sub_sub_sub_cancel_right] at delta
    exact delta
  · apply (hPy _).mp
    rw [map_sub, ← hρ]
    exact h.2 ⟨ρ b, hP b⟩

namespace AbelianVarieties.NOSProofs.UnramifiedCriterion

universe u v

namespace ResidueFields

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S]

/-- Identify the quotient by a maximal ideal with its residue field. -/
noncomputable def quotEquiv (p : Ideal R) [p.IsMaximal] : (R ⧸ p) ≃+* p.ResidueField :=
  (AlgEquiv.ofBijective (Algebra.ofId (R ⧸ p) p.ResidueField)
    (Ideal.bijective_algebraMap_quotient_residueField p)).toRingEquiv

theorem quotEquiv_mk (p : Ideal R) [p.IsMaximal] (r : R) :
    quotEquiv p (Ideal.Quotient.mk p r) = algebraMap R p.ResidueField r := by
  exact (IsScalarTower.algebraMap_apply R (R ⧸ p) p.ResidueField r).symm

theorem main [IsDedekindDomain S] [Algebra.EssFiniteType R S]
    (p : Ideal R) [p.IsMaximal] (P : Ideal S) [P.IsPrime] [P.LiesOver p] (hP : P ≠ ⊥)
    (he : P.ramificationIdx R = 1)
    [Algebra.IsSeparable (R ⧸ p) (S ⧸ P)] : Algebra.IsUnramifiedAt R P := by
  have : P.IsMaximal := Ideal.IsPrime.isMaximal inferInstance hP
  let : Field (R ⧸ p) := Ideal.Quotient.field p
  let : Field (S ⧸ P) := Ideal.Quotient.field P
  let : Algebra (Localization.AtPrime p) (Localization.AtPrime P) :=
    Localization.AtPrime.algebraOfLiesOver p P
  have compat :
      (algebraMap p.ResidueField P.ResidueField).comp (quotEquiv p).toRingHom =
        (quotEquiv P).toRingHom.comp (algebraMap (R ⧸ p) (S ⧸ P)) := by
    apply RingHom.ext
    intro x
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
    change algebraMap p.ResidueField P.ResidueField (quotEquiv p (Ideal.Quotient.mk p r)) =
      quotEquiv P (Ideal.Quotient.mk P (algebraMap R S r))
    rw [quotEquiv_mk, quotEquiv_mk, ← IsScalarTower.algebraMap_apply R S P.ResidueField,
      ← IsScalarTower.algebraMap_apply R p.ResidueField P.ResidueField]
  have sep : Algebra.IsSeparable p.ResidueField P.ResidueField :=
    Algebra.IsSeparable.of_equiv_equiv (quotEquiv p) (quotEquiv P) compat
  obtain rfl := Ideal.LiesOver.over (p := p) (P := P)
  exact Ideal.ramificationIdx_eq_one_iff_of_isSeparable.mp he

end ResidueFields

theorem _root_.Algebra.isUnramifiedAt_of_ramificationIdx_eq_one_of_isSeparable
    {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S]
    [IsDedekindDomain S] [Algebra.EssFiniteType R S]
    (p : Ideal R) [p.IsMaximal] (P : Ideal S) [P.IsPrime] [P.LiesOver p] (hP : P ≠ ⊥)
    (he : P.ramificationIdx R = 1) [Algebra.IsSeparable (R ⧸ p) (S ⧸ P)] :
    Algebra.IsUnramifiedAt R P :=
  ResidueFields.main p P hP he

end AbelianVarieties.NOSProofs.UnramifiedCriterion

namespace AbelianVarieties.NOSProofs.InertiaTriviality

open HilbertRamification.Dedekind

namespace P2mInertiaTrivial

variable {A B : Type*} [CommRing A] [IsDedekindDomain A] [CommRing B] [IsDedekindDomain B]
  [Algebra A B] [Module.Finite A B] [Module.IsTorsionFree A B]
  (G : Type*) [Group G] [Finite G] [MulSemiringAction G B] [IsGaloisGroup G A B]
  {p : Ideal A} (P : Ideal B)

theorem ramificationIdxIn_mul_inertiaDegIn_eq_card_stabilizer [p.IsMaximal]
    [P.IsMaximal] [P.LiesOver p] :
    p.ramificationIdxIn B * p.inertiaDegIn B = Nat.card (MulAction.stabilizer G P) := by
  apply mul_left_cancel₀ (IsDedekindDomain.primesOver_ncard_ne_zero p B)
  exact (Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn p B G).trans
    (dedekindRamification_ncard_primesOver_mul_decomposition_card p P G).symm

omit [IsDedekindDomain A] [IsDedekindDomain B] [Module.Finite A B] [Module.IsTorsionFree A B] in
theorem card_stabilizer_eq_card_inertia_mul_card_aut [p.IsMaximal] [P.IsMaximal] [P.LiesOver p] :
    Nat.card (MulAction.stabilizer G P) =
      Nat.card (P.inertia G) * Nat.card ((B ⧸ P) ≃ₐ[A ⧸ p] (B ⧸ P)) := by
  refine (dedekindRamification_decomposition_card_eq_quotient_card_mul_inertia_card P G).trans ?_
  rw [mul_comm]
  exact congrArg (Nat.card (P.inertia G) * ·) (Nat.card_congr
    (dedekindRamification_decompositionQuotientInertiaEquivResidueGalois p P G).toEquiv)

theorem inertia_eq_bot_iff (hpb : p ≠ ⊥) [p.IsMaximal] [P.IsMaximal] [P.LiesOver p] :
    P.inertia G = ⊥ ↔ p.ramificationIdxIn B = 1 ∧ Algebra.IsSeparable (A ⧸ p) (B ⧸ P) := by
  let : Field (A ⧸ p) := Ideal.Quotient.field p
  let : Field (B ⧸ P) := Ideal.Quotient.field P
  have size : Nat.card (P.inertia G) =
      P.ramificationIdx A * Field.finInsepDegree (A ⧸ p) (B ⧸ P) :=
    inertia_card_eq_ramificationIdx_mul_finInsepDegree p hpb P G
  rw [Ideal.ramificationIdxIn_eq_ramificationIdx p P G, isSeparable_iff_finInsepDegree_eq_one]
  constructor
  · intro trivial
    rw [trivial, Subgroup.card_bot] at size
    exact ⟨Nat.eq_one_of_mul_eq_one_right size.symm, Nat.eq_one_of_mul_eq_one_left size.symm⟩
  · rintro ⟨e, f⟩
    apply Subgroup.eq_bot_of_card_eq
    rw [size, e, f, one_mul]

end P2mInertiaTrivial

theorem _root_.Ideal.inertia_eq_bot_iff_ramificationIdxIn_eq_one_and_isSeparable
    {A B : Type*} [CommRing A] [IsDedekindDomain A] [CommRing B] [IsDedekindDomain B]
    [Algebra A B] [Module.Finite A B] [Module.IsTorsionFree A B]
    (G : Type*) [Group G] [Finite G] [MulSemiringAction G B] [IsGaloisGroup G A B]
    {p : Ideal A} (hpb : p ≠ ⊥) [p.IsMaximal] (P : Ideal B) [P.IsMaximal] [P.LiesOver p] :
    P.inertia G = ⊥ ↔ p.ramificationIdxIn B = 1 ∧ Algebra.IsSeparable (A ⧸ p) (B ⧸ P) :=
  P2mInertiaTrivial.inertia_eq_bot_iff G P hpb

end AbelianVarieties.NOSProofs.InertiaTriviality

namespace AbelianVarieties.NOSProofs.UnramifiedSplitting

universe u

namespace P2mEtaleSplitting

open IntermediateField

section PiFactor

variable (K : Type*) [Field K] {I : Type u} [Finite I] (Ai : I → Type u) [∀ i, Field (Ai i)]
  [∀ i, Algebra K (Ai i)] {Ω : Type*} [Field Ω] [Algebra K Ω]


omit [Finite I] in
theorem kernel_le [DecidableEq I] (φ : (Π i, Ai i) →ₐ[K] Ω) (i : I)
    (hi : φ (Pi.single i 1) = 1) :
      RingHom.ker (Pi.evalAlgHom K Ai i).toRingHom ≤ RingHom.ker φ.toRingHom := by
  intro x hx
  have zero : x i = 0 := RingHom.mem_ker.mp hx
  have annihilate : x * Pi.single i 1 = 0 := by
    funext j
    by_cases eq : j = i
    · subst j
      rw [Pi.mul_apply, zero, zero_mul, Pi.zero_apply]
    · rw [Pi.mul_apply, Pi.single_eq_of_ne eq, mul_zero, Pi.zero_apply]
  change φ x = 0
  rw [← mul_one (φ x), ← hi, ← map_mul, annihilate, map_zero]

/-- Factor through evaluation at the component selected by the idempotent. -/
noncomputable def factorHom [DecidableEq I] (φ : (Π i, Ai i) →ₐ[K] Ω) (i : I)
    (hi : φ (Pi.single i 1) = 1) : Ai i →ₐ[K] Ω :=
  AlgHom.liftOfSurjective (Pi.evalAlgHom K Ai i) (Function.surjective_eval i) φ
    (kernel_le K Ai φ i hi)

omit [Finite I] in
theorem factorHom_apply [DecidableEq I] (φ : (Π i, Ai i) →ₐ[K] Ω) (i : I)
    (hi : φ (Pi.single i 1) = 1) (a : Ai i) : factorHom K Ai φ i hi a = φ (Pi.single i a) := by
  have h := AlgHom.liftOfSurjective_apply (Pi.evalAlgHom K Ai i)
    (Function.surjective_eval i) φ (kernel_le K Ai φ i hi) (Pi.single i a)
  change factorHom K Ai φ i hi ((Pi.single i a : Π j, Ai j) i) = _ at h
  rwa [Pi.single_eq_same] at h

theorem exists_eq_comp_evalAlgHom (φ : (Π i, Ai i) →ₐ[K] Ω) :
    ∃ (i : I) (ψ : Ai i →ₐ[K] Ω), ∀ x, φ x = ψ (x i) := by
  classical
  let : Fintype I := Fintype.ofFinite I
  have nz : ∑ i, φ (Pi.single i (1 : Ai i)) ≠ 0 := by
    rw [← map_sum, Finset.univ_sum_single (fun i => (1 : Ai i))]
    change φ 1 ≠ 0
    rw [map_one]
    exact one_ne_zero
  obtain ⟨i, _, nonzero⟩ := Finset.exists_ne_zero_of_sum_ne_zero nz
  have unit : φ (Pi.single i 1) = 1 := by
    apply mul_left_cancel₀ nonzero
    rw [← map_mul, ← Pi.single_mul, mul_one, mul_one]
  refine ⟨i, factorHom K Ai φ i unit, fun x => ?_⟩
  exact (AlgHom.liftOfSurjective_apply (Pi.evalAlgHom K Ai i)
    (Function.surjective_eval i) φ (kernel_le K Ai φ i unit) x).symm

end PiFactor

theorem exists_isGalois_forall_algHom_apply_mem
    (K : Type u) [Field K] (E : Type u) [CommRing E] [Algebra K E]
    [Module.Finite K E] [Algebra.FormallyUnramified K E]
    (Ω : Type*) [Field Ω] [Algebra K Ω] [Normal K Ω] :
    ∃ L : IntermediateField K Ω, FiniteDimensional K L ∧ IsGalois K L ∧
      ∀ (φ : E →ₐ[K] Ω) (e : E), φ e ∈ L := by
  classical
  have : IsArtinianRing E := IsArtinianRing.of_finite K E
  let : Fintype (E →ₐ[K] Ω) := Fintype.ofFinite _
  have point (φ : E →ₐ[K] Ω) :
      ∃ D : FiniteGaloisIntermediateField K Ω, ∀ e, φ e ∈ D.toIntermediateField := by
    have : (RingHom.ker φ.toRingHom).IsMaximal := (RingHom.ker_isPrime φ.toRingHom).isMaximal'
    let : Field (E ⧸ RingHom.ker φ.toRingHom) := Ideal.Quotient.field _
    have : Algebra.IsSeparable K (E ⧸ RingHom.ker φ.toRingHom) :=
      Algebra.FormallyUnramified.isSeparable K _
    let D : FiniteGaloisIntermediateField K Ω :=
      { toIntermediateField := normalClosure K (E ⧸ RingHom.ker φ.toRingHom) Ω
        finiteDimensional := normalClosure.is_finiteDimensional K (E ⧸ RingHom.ker φ.toRingHom) Ω
        isGalois := IsGalois.normalClosure_of_isSeparable K (E ⧸ RingHom.ker φ.toRingHom) Ω }
    refine ⟨D, fun e => ?_⟩
    refine AlgHom.fieldRange_le_normalClosure (Ideal.kerLiftAlg φ) ?_
    exact ⟨Ideal.Quotient.mk _ e, Ideal.kerLiftAlg_mk φ e⟩
  choose D mem using point
  let L := Finset.univ.sup D
  refine ⟨L.toIntermediateField, L.finiteDimensional, L.isGalois, fun φ e => ?_⟩
  have bound : D φ ≤ L := Finset.le_sup (Finset.mem_univ φ)
  exact (FiniteGaloisIntermediateField.le_iff _ _).mp bound (mem φ e)

end P2mEtaleSplitting

theorem _root_.Algebra.FormallyUnramified.exists_isGalois_forall_algHom_apply_mem
    (K : Type u) [Field K] (E : Type u) [CommRing E] [Algebra K E]
    [Module.Finite K E] [Algebra.FormallyUnramified K E]
    (Ω : Type*) [Field Ω] [Algebra K Ω] [Normal K Ω] :
    ∃ L : IntermediateField K Ω, FiniteDimensional K L ∧ IsGalois K L ∧
      ∀ (φ : E →ₐ[K] Ω) (e : E), φ e ∈ L :=
  P2mEtaleSplitting.exists_isGalois_forall_algHom_apply_mem K E Ω

end AbelianVarieties.NOSProofs.UnramifiedSplitting

/-- Flat local extensions sharing a total fraction field are isomorphisms.
Descending units also descends every nonunit by taking its complement. -/
theorem IsLocalRing.bijective_algebraMap_of_flat_of_isLocalHom_of_isFractionRing
    {A B F : Type*} [CommRing A] [CommRing B] [Field F] [IsLocalRing A] [IsLocalRing B]
    [Algebra A B] [Algebra A F] [Algebra B F] [IsScalarTower A B F]
    [IsFractionRing A F] [IsFractionRing B F] [IsLocalHom (algebraMap A B)] [Module.Flat A B] :
    Function.Bijective (algebraMap A B) := by
  have : Module.FaithfullyFlat A B := Module.FaithfullyFlat.of_flat_of_isLocalHom
  have descend (b : B) (hb : IsUnit b) : ∃ a, algebraMap A B a = b := by
    obtain ⟨a, _, ha⟩ :=
      exists_isUnit_eq_algebraMap_of_isUnit_of_faithfullyFlat (A := A) (D := B)
        (c := algebraMap B F b) (RingHom.id F) (IsScalarTower.algebraMap_apply A B F) hb rfl
    exact ⟨a, IsFractionRing.injective B F
      ((IsScalarTower.algebraMap_apply A B F a).symm.trans ha.symm)⟩
  constructor
  · intro x y eq
    apply IsFractionRing.injective A F
    rw [IsScalarTower.algebraMap_apply A B F, IsScalarTower.algebraMap_apply A B F, eq]
  · intro b
    rcases IsLocalRing.isUnit_or_isUnit_one_sub_self b with h | h
    · exact descend b h
    obtain ⟨a, ha⟩ := descend _ h
    exact ⟨1 - a, by rw [map_sub, map_one, ha, sub_sub_cancel]⟩

section

namespace AbelianVarieties
namespace NOSProofs
namespace UnramifiedDVRExtension
universe u v

open Polynomial

theorem
    _root_.IsDiscreteValuationRing.exists_finite_etale_dvr_map_maximalIdeal_eq_residueField_algEquiv
    (R : Type u) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    (k' : Type v) [Field k'] [Algebra (IsLocalRing.ResidueField R) k'] [FiniteDimensional
        (IsLocalRing.ResidueField R) k']
    [Algebra.IsSeparable (IsLocalRing.ResidueField R) k'] :
    ∃ (R' : Type u) (_ : CommRing R') (_ : IsDomain R') (_ : IsDiscreteValuationRing R') (_ :
        Algebra R R')
      (_ : Module.Finite R R') (_ : Algebra.Etale R R') (_ : Module.FaithfullyFlat R R')
      (_ : IsLocalHom (algebraMap R R')),
      Ideal.map (algebraMap R R') (IsLocalRing.maximalIdeal R) = IsLocalRing.maximalIdeal R' ∧
      Nonempty (k' ≃ₐ[IsLocalRing.ResidueField R] IsLocalRing.ResidueField R') := by
  classical
  let pb := Field.powerBasisOfFiniteOfSeparable (IsLocalRing.ResidueField R) k'
  have hint : IsIntegral (IsLocalRing.ResidueField R) pb.gen := IsIntegral.of_finite _ _
  set g : (IsLocalRing.ResidueField R)[X] := minpoly (IsLocalRing.ResidueField R) pb.gen with hg
  have hgm : g.Monic := minpoly.monic hint
  have hgi : Irreducible g := minpoly.irreducible hint
  have hgs : g.Separable := Algebra.IsSeparable.isSeparable (IsLocalRing.ResidueField R) pb.gen
  obtain ⟨F, hFg, -, hFm⟩ := Polynomial.lifts_and_degree_eq_and_monic
    (Polynomial.mem_lifts_of_surjective (IsLocalRing.residue_surjective (R := R)) g) hgm
  have hFirr : Irreducible (F.map (IsLocalRing.residue R)) := hFg.symm ▸ hgi
  have hFsep : (F.map (IsLocalRing.residue R)).Separable := hFg.symm ▸ hgs
  have : IsLocalRing (AdjoinRoot F) := AdjoinRoot.isLocalRing_of_irreducible_map_residue hFm hFirr
  have : Module.Finite R (AdjoinRoot F) := hFm.finite_adjoinRoot
  have : Algebra.Etale R (AdjoinRoot F) :=
    Stacks.Etale.ResidueFieldColimit.etale_adjoinRoot_of_separable hFm hFirr hFsep
  have hlh : IsLocalHom (algebraMap R (AdjoinRoot F)) := by
    rw [AdjoinRoot.algebraMap_eq]
    exact AdjoinRoot.isLocalHom_of_monic hFm
  have : Module.FaithfullyFlat R (AdjoinRoot F) := Module.FaithfullyFlat.of_flat_of_isLocalHom
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible R
  obtain ⟨hdom, hdvr, -, -⟩ :=
    IsDiscreteValuationRing.of_formallyUnramified (A := R) (S := AdjoinRoot F) hϖ
  have hmR' : IsLocalRing.maximalIdeal (AdjoinRoot F) =
      (IsLocalRing.maximalIdeal R).map (AdjoinRoot.of F) :=
    AdjoinRoot.maximalIdeal_eq_map_maximalIdeal hFirr
  let θ₀ : IsLocalRing.ResidueField (AdjoinRoot F) ≃+* AdjoinRoot (F.map (IsLocalRing.residue R)) :=
    (Ideal.quotEquivOfEq hmR').trans
      (AdjoinRoot.quotEquivQuotMap F (IsLocalRing.maximalIdeal R)).toRingEquiv
  let θ : IsLocalRing.ResidueField (AdjoinRoot F) ≃ₐ[IsLocalRing.ResidueField R]
      AdjoinRoot (F.map (IsLocalRing.residue R)) := AlgEquiv.ofCommutes (e := θ₀) fun x => by
    obtain ⟨r, rfl⟩ := IsLocalRing.residue_surjective x
    rw [IsLocalRing.ResidueField.algebraMap_residue, AdjoinRoot.algebraMap_eq,
      AdjoinRoot.algebraMap_eq]
    change AdjoinRoot.quotEquivQuotMap F (IsLocalRing.maximalIdeal R)
        (Ideal.quotEquivOfEq hmR' (Ideal.Quotient.mk _ (AdjoinRoot.mk F (C r)))) =
      AdjoinRoot.mk (F.map (IsLocalRing.residue R)) (C (IsLocalRing.residue R r))
    rw [Ideal.quotEquivOfEq_mk, AdjoinRoot.quotEquivQuotMap_apply_mk, Polynomial.map_C]
    rfl
  have h₁ : aeval (AdjoinRoot.root (F.map (IsLocalRing.residue R))) (minpoly
      (IsLocalRing.ResidueField R) pb.gen) = 0 := by
    rw [← hg, ← hFg, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
  have h₂ : aeval pb.gen (F.map (IsLocalRing.residue R)) = 0 := by
    rw [hFg]; exact minpoly.aeval _ _
  let e : AdjoinRoot (F.map (IsLocalRing.residue R)) ≃ₐ[IsLocalRing.ResidueField R] k' :=
    AdjoinRoot.equiv' _ pb h₁ h₂
  exact ⟨AdjoinRoot F, inferInstance, hdom, hdvr, inferInstance, inferInstance, inferInstance,
    inferInstance, hlh, by rw [AdjoinRoot.algebraMap_eq, ← hmR'], ⟨(θ.trans e).symm⟩⟩

end UnramifiedDVRExtension
end NOSProofs
end AbelianVarieties
end

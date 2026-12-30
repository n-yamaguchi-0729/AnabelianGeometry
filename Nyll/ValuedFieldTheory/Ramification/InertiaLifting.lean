/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.FieldTheory.Galois.IsGaloisGroup
public import Mathlib.FieldTheory.Galois.Profinite
public import Mathlib.FieldTheory.KrullTopology
public import Mathlib.FieldTheory.Normal.Basic
public import Mathlib.FieldTheory.PurelyInseparable.Basic
public import Mathlib.FieldTheory.SeparableClosure
public import Mathlib.Order.Lex
public import Mathlib.RingTheory.IntegralClosure.IntegralRestrict
public import Mathlib.RingTheory.Invariant.Profinite
public import Mathlib.RingTheory.IsGaloisGroup.Basic
public import Mathlib.RingTheory.Localization.Integral
public import Mathlib.RingTheory.Valuation.LocalSubring
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Ring
public import Nyll.ValuedFieldTheory.Ramification.InertiaSubgroup
import Nyll.ValuedFieldTheory.Valuation.ComapResidueCharacteristic
import Nyll.ValuedFieldTheory.Valuation.Subring.Nonunits

import Mathlib.Algebra.Polynomial.Eval.Coeff
import Nyll.ValuedFieldTheory.Valuation.DiscreteValuationField.ChevalleyExtension
import Nyll.ValuedFieldTheory.Valuation.Subring.AlgebraicCoarsening
import Nyll.ValuedFieldTheory.Valuation.Subring.Arithmetic.MemSubMemNonunits
import Nyll.ValuedFieldTheory.Ramification.HilbertRamification.BaseChange

/-!
# Lifting inertia to normal extensions

For a finite Galois extension, compare two residue maps on the ring of
elements integral at both embeddings and all their conjugates. The orbit
polynomial of a polynomial of test elements forces a single automorphism
to match both maps. Clearing a common denominator extends the congruence
to the valuation ring. Compactness passes to the separable closure and
Frobenius powers handle the remaining purely inseparable extension.
-/

@[expose] public section

open IsLocalRing
open scoped Pointwise

universe u

namespace ValuationSubring

section Orbit
open Polynomial

/-- On a finite group orbit, matching the invariant coefficients determines
an entire ring map up to one group element. -/
private theorem orbit_specialization {B k : Type*} [CommRing B] [Field k]
    (G : Type*) [Group G] [Finite G] [MulSemiringAction G B]
    (f g : B →+* k) (h : ∀ b : B, (∀ σ : G, σ • b = b) → f b = g b) :
    ∃ σ : G, ∀ b : B, g (σ • b) = f b := by
  classical
  let : Fintype G := Fintype.ofFinite G
  by_contra! bad
  choose b hb using bad
  let e : G ↪ ℕ := (Fintype.equivFin G).toEmbedding.trans Fin.valEmbedding
  let p := ∑ σ : G, monomial (e σ) (b σ)
  have hp (σ : G) : p.coeff (e σ) = b σ := by
    unfold p
    rw [finsetSum_coeff, Finset.sum_eq_single_of_mem σ (Finset.mem_univ _),
      coeff_monomial_same]
    intro τ _ hτ
    exact coeff_monomial_of_ne _ (fun h ↦ hτ (e.injective h.symm))
  let Q := MulSemiringAction.charpoly G p
  have hQ : Q.map (mapRingHom f) = Q.map (mapRingHom g) := by
    ext n m
    simp only [coeff_map, coe_mapRingHom]
    apply h
    intro σ
    rw [← AddMonoidAlgebra.coeff_smul_apply]
    exact congrArg (fun r : B[X] ↦ r.coeff m) (MulSemiringAction.smul_coeff_charpoly p n σ)
  have zero : (Q.map (mapRingHom g)).eval (p.map f) = 0 := by
    rw [← hQ]
    change (Q.map (mapRingHom f)).eval (mapRingHom f p) = 0
    rw [eval_map, eval₂_at_apply, show Q.eval p = 0 from MulSemiringAction.eval_charpoly G p,
      map_zero]
  simp only [Q, MulSemiringAction.charpoly_eq, Polynomial.map_prod, Polynomial.map_sub,
    Polynomial.map_X, Polynomial.map_C, eval_prod, eval_sub, eval_X, eval_C,
    coe_mapRingHom] at zero
  obtain ⟨σ, _, hσ⟩ := Finset.prod_eq_zero_iff.mp zero
  have he := congrArg (fun r : k[X] ↦ r.coeff (e σ)) (sub_eq_zero.mp hσ)
  simp only [coeff_map, AddMonoidAlgebra.coeff_smul_apply, hp] at he
  exact hb σ he.symm

end Orbit

section Finite

variable {E Ω : Type u} [Field E] [Field Ω]

private theorem finite_congruence (L : Type u) [Field L] [Algebra L E]
    [FiniteDimensional L E] [IsGalois L E] (A : ValuationSubring Ω) (f g : E →+* Ω)
    (h : ∀ a : L, f (algebraMap L E a) ∈ A →
      g (algebraMap L E a) - f (algebraMap L E a) ∈ A.nonunits) :
    ∃ σ : E ≃ₐ[L] E, ∀ x : E, f x ∈ A → g (σ x) - f x ∈ A.nonunits := by
  classical
  let G := E ≃ₐ[L] E
  let m : Bool → E →+* Ω := fun i ↦ cond i g f
  let V (i : G × Bool) := A.comap ((m i.2).comp i.1.toRingEquiv.toRingHom)
  let B : Subring E := ⨅ i, (V i).toSubring
  have lift (x : B) (σ : G) (i : Bool) : m i (σ x) ∈ A :=
    Subring.mem_iInf.mp x.property (σ, i)
  let : MulSemiringAction G B :=
    { smul := fun σ x ↦ ⟨σ x, Subring.mem_iInf.mpr fun i ↦ lift x (i.1 * σ) i.2⟩
      smul_one := fun σ ↦ Subtype.ext (map_one σ)
      smul_zero := fun σ ↦ Subtype.ext (map_zero σ)
      smul_mul := fun σ x y ↦ Subtype.ext (map_mul σ (x : E) (y : E))
      smul_add := fun σ x y ↦ Subtype.ext (map_add σ (x : E) (y : E))
      one_smul := fun _ ↦ rfl
      mul_smul := fun _ _ _ ↦ rfl }
  let F : B →+* A := (f.comp B.subtype).codRestrict A.toSubring fun x ↦ lift x 1 false
  let H : B →+* A := (g.comp B.subtype).codRestrict A.toSubring fun x ↦ lift x 1 true
  have agree (x : B) (hx : ∀ σ : G, σ • x = x) :
      ((residue A).comp F) x = ((residue A).comp H) x := by
    obtain ⟨a, ha⟩ := (IsGalois.mem_range_algebraMap_iff_fixed (F := L) (x : E)).mpr
      (fun σ ↦ congrArg Subtype.val (hx σ))
    have he : g x - f x ∈ A.nonunits := by
      rw [← ha]
      exact h a (by rw [ha]; exact (F x).property)
    exact (Ideal.Quotient.eq.mpr ((A.coe_mem_nonunits_iff (a := H x - F x)).mp he)).symm
  obtain ⟨σ, hσ⟩ := orbit_specialization G ((residue A).comp F) ((residue A).comp H) agree
  refine ⟨σ, fun x hx ↦ ?_⟩
  obtain ⟨d, hd, hdx, hu⟩ := exists_mul_mem_forall V x
  let b : B := ⟨d, Subring.mem_iInf.mpr hd⟩
  let c : B := ⟨d * x, Subring.mem_iInf.mpr hdx⟩
  have hb : A.valuation (f d) = 1 :=
    (A.valuation_comap_isEquiv ((m false).comp (1 : G).toRingEquiv.toRingHom)).eq_one_iff_eq_one.mpr
      (hu (1, false) hx)
  have hc : A.valuation (g (σ d)) = 1 := by
    have hunit : IsUnit (F b) := (A.valuation_eq_one_iff _).mpr hb
    have hn : residue A (H (σ • b)) ≠ 0 :=
      (hσ b).trans_ne ((residue_ne_zero_iff_isUnit _).mpr hunit)
    exact (A.valuation_eq_one_iff _).mp ((residue_ne_zero_iff_isUnit _).mp hn)
  have diff (y : B) : g (σ y) - f y ∈ A.nonunits :=
    (A.coe_mem_nonunits_iff (a := H (σ • y) - F y)).mpr (Ideal.Quotient.eq.mp (hσ y))
  have hmul : g (σ d) * (g (σ x) - f x) ∈ A.nonunits := by
    have hh := A.nonunits.sub_mem (diff c) (A.mul_mem_nonunits (diff b) hx)
    change g (σ (d * x)) - f (d * x) - (g (σ d) - f d) * f x ∈ A.nonunits at hh
    rw [map_mul, map_mul, map_mul, sub_mul, sub_sub_sub_cancel_right, ← mul_sub] at hh
    exact hh
  rwa [A.mem_nonunits_iff, map_mul, hc, one_mul, ← A.mem_nonunits_iff] at hmul

end Finite

private theorem galois_congruence (L : Type u) [Field L] {S Ω : Type u}
    [Field S] [Field Ω] [Algebra L S] [IsGalois L S]
    (A : ValuationSubring Ω) (f g : S →+* Ω)
    (h : ∀ a : L, f (algebraMap L S a) ∈ A →
      g (algebraMap L S a) - f (algebraMap L S a) ∈ A.nonunits) :
    ∃ σ : S ≃ₐ[L] S, ∀ x : S, f x ∈ A → g (σ x) - f x ∈ A.nonunits := by
  let C (E : FiniteGaloisIntermediateField L S) : Set (S ≃ₐ[L] S) :=
    {σ | ∀ x : S, x ∈ E.toIntermediateField → f x ∈ A → g (σ x) - f x ∈ A.nonunits}
  have nonempty (E : FiniteGaloisIntermediateField L S) : (C E).Nonempty := by
    let i := algebraMap E S
    have hb (a : L) (ha : (f.comp i) (algebraMap L E a) ∈ A) :
        (g.comp i) (algebraMap L E a) - (f.comp i) (algebraMap L E a) ∈ A.nonunits := by
      simp only [RingHom.comp_apply, i, ← IsScalarTower.algebraMap_apply] at ha ⊢
      exact h a ha
    obtain ⟨ρ, hr⟩ := finite_congruence L A (f.comp i) (g.comp i) hb
    refine ⟨ρ.liftNormal S, fun x hx hfx ↦ ?_⟩
    let y : E := ⟨x, hx⟩
    change g (ρ.liftNormal S (algebraMap E S y)) - f x ∈ A.nonunits
    rw [ρ.liftNormal_commutes S]
    exact hr y hfx
  have closed (E : FiniteGaloisIntermediateField L S) : IsClosed (C E) := by
    let T : Set (E ≃ₐ[L] E) := {ρ | ∀ x : E, f x ∈ A → g (ρ x) - f x ∈ A.nonunits}
    have he : C E = (AlgEquiv.restrictNormalHom E) ⁻¹' T := by
      ext σ
      change (∀ x : S, x ∈ E.toIntermediateField → f x ∈ A → g (σ x) - f x ∈ A.nonunits) ↔
        ∀ x : E, f x ∈ A → g (algebraMap E S (σ.restrictNormal E x)) - f x ∈ A.nonunits
      simp only [AlgEquiv.restrictNormal_commutes]
      exact ⟨fun a x ↦ a x x.property, fun a x hx ↦ a ⟨x, hx⟩⟩
    rw [he]
    exact (isClosed_discrete T).preimage
      (InfiniteGalois.restrictNormalHom_continuous E.toIntermediateField)
  have directed : Directed (· ⊇ ·) C := by
    intro E F
    refine ⟨E ⊔ F, ?_, ?_⟩
    · exact fun σ hσ x hx ↦ hσ x ((show E ≤ E ⊔ F from le_sup_left) hx)
    · exact fun σ hσ x hx ↦ hσ x ((show F ≤ E ⊔ F from le_sup_right) hx)
  obtain ⟨σ, hs⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed C
    directed nonempty (fun E ↦ (closed E).isCompact) closed
  refine ⟨σ, fun x ↦ ?_⟩
  exact Set.mem_iInter.mp hs (FiniteGaloisIntermediateField.adjoin L {x}) x
    (FiniteGaloisIntermediateField.subset_adjoin L {x} (Set.mem_singleton _))

end ValuationSubring

namespace AbelianVarieties.NOSProofs.ValuationInertiaLifting.ValuationSubring.InertiaLift

open _root_.ValuationSubring
open HilbertRamification.ValuationSubring

section

variable {K L E : Type*} [Field K] [Field L] [Field E] [Algebra K L] [Algebra L E]

theorem exists_comap_eq (A₀ : ValuationSubring L) :
    ∃ A : ValuationSubring E, A.comap (algebraMap L E) = A₀ := by
  obtain ⟨A, _, _, he⟩ :=
    ValuationTheory.DiscreteValuationField.Valuation.exists_extension_valuationSubring
      (L := E) A₀.valuation
  refine ⟨A, SetLike.ext fun x ↦ ?_⟩
  rw [← A₀.valuationSubring_valuation]
  exact he x

theorem algebraMap_mem_nonunits_iff (A₀ : ValuationSubring L) {A : ValuationSubring E}
    (hA : A.comap (algebraMap L E) = A₀) (x : L) :
    algebraMap L E x ∈ A.nonunits ↔ x ∈ A₀.nonunits := by
  subst A₀
  exact (A.mem_nonunits_comap_iff _ x).symm

theorem comap_smul_of_commutes [Algebra K E] (σ : E ≃ₐ[K] E) (τ : L ≃ₐ[K] L)
    (h : ∀ x : L, σ (algebraMap L E x) = algebraMap L E (τ x)) (A : ValuationSubring E) :
    (σ • A).comap (algebraMap L E) = τ • A.comap (algebraMap L E) := by
  apply SetLike.ext
  intro x
  obtain ⟨y, rfl⟩ := τ.surjective x
  rw [mem_comap, ← h]
  exact (smul_mem_pointwise_smul_iff (g := σ) (S := A) (x := algebraMap L E y)).trans
    (smul_mem_pointwise_smul_iff (g := τ) (S := A.comap (algebraMap L E)) (x := y)).symm

theorem smul_eq_of_mem_inertiaSubgroupIn (A : ValuationSubring L) {τ : L ≃ₐ[K] L}
    (h : τ ∈ A.inertiaSubgroupIn K) :
    τ • A = A ∧ ∀ a ∈ A, τ a - a ∈ A.nonunits := by
  obtain ⟨d, hd, rfl⟩ := (A.mem_inertiaSubgroupIn_iff K).mp h
  exact ⟨d.property, fun a ha ↦ (mem_inertiaGroup_iff_sub_mem_nonunits A d).mp hd ⟨a, ha⟩⟩

theorem mem_inertiaSubgroupIn_of {σ : L ≃ₐ[K] L} {A : ValuationSubring L} (hσ : σ • A = A)
    (h : ∀ a ∈ A, σ a - a ∈ A.nonunits) : σ ∈ A.inertiaSubgroupIn K :=
  (A.mem_inertiaSubgroupIn_iff K).mpr ⟨⟨σ, hσ⟩,
    (mem_inertiaGroup_iff_sub_mem_nonunits A _).mpr (fun a ↦ h a a.property), rfl⟩

end

end AbelianVarieties.NOSProofs.ValuationInertiaLifting.ValuationSubring.InertiaLift

namespace ValuationSubring

open AbelianVarieties.NOSProofs.ValuationInertiaLifting.ValuationSubring.InertiaLift

/-- Lift an inertia automorphism at any chosen prolongation of the valuation. -/
theorem exists_inertia_lift_at (K : Type u) [Field K] {L : Type u} [Field L] [Algebra K L]
    {Ω : Type u} [Field Ω] [Algebra K Ω] [Algebra L Ω] [IsScalarTower K L Ω] [Normal K Ω]
    (A : ValuationSubring Ω) (τ : L ≃ₐ[K] L)
    (hτ : τ ∈ (A.comap (algebraMap L Ω)).inertiaSubgroupIn K) :
    ∃ σ : Ω ≃ₐ[K] Ω, σ ∈ A.inertiaSubgroupIn K ∧
      ∀ x : L, σ (algebraMap L Ω x) = algebraMap L Ω (τ x) := by
  have : Normal L Ω := Normal.tower_top_of_normal K L Ω
  let S := separableClosure L Ω
  have : IsGalois L S := separableClosure.isGalois L Ω
  have : IsPurelyInseparable S Ω := separableClosure.isPurelyInseparable L Ω
  let ψ := τ.liftNormal Ω
  let f := algebraMap S Ω
  let g := ψ.toRingEquiv.toRingHom.comp f
  have hb (a : L) (ha : f (algebraMap L S a) ∈ A) :
      g (algebraMap L S a) - f (algebraMap L S a) ∈ A.nonunits := by
    have hf (b : L) : f (algebraMap L S b) = algebraMap L Ω b :=
      (IsScalarTower.algebraMap_apply L S Ω b).symm
    change ψ (f (algebraMap L S a)) - f (algebraMap L S a) ∈ A.nonunits
    rw [hf, τ.liftNormal_commutes Ω, ← map_sub, ← mem_nonunits_comap_iff]
    rw [hf] at ha
    exact (smul_eq_of_mem_inertiaSubgroupIn _ hτ).2 a ha
  obtain ⟨ρ, hρ⟩ := galois_congruence L A f g hb
  let σ := ψ * (ρ.liftNormal Ω).restrictScalars K
  have hσ (x : Ω) (hx : x ∈ A) : σ x - x ∈ A.nonunits := by
    let p := ringExpChar S
    have : ExpChar Ω p := expChar_of_injective_ringHom f.injective p
    obtain ⟨n, y, hy⟩ := IsPurelyInseparable.pow_mem S p x
    have hy' : f y ∈ A := by
      change algebraMap S Ω y ∈ A
      rw [hy]
      exact pow_mem hx _
    have hdiff := hρ y hy'
    change ψ (algebraMap S Ω (ρ y)) - algebraMap S Ω y ∈ A.nonunits at hdiff
    rw [← ρ.liftNormal_commutes Ω, hy] at hdiff
    have hn : p ^ n ≠ 0 := pow_ne_zero _ (expChar_pos S p).ne'
    rw [A.mem_nonunits_iff, ← pow_lt_one_iff hn, ← map_pow, sub_pow_expChar_pow,
      ← map_pow, ← A.mem_nonunits_iff]
    exact hdiff
  have he : A = A.comap σ.toRingEquiv.toRingHom := by
    apply eq_of_le_of_comap_eq (K := K)
    · intro x hx
      change σ x ∈ A
      simpa only [sub_add_cancel] using A.add_mem _ _ (A.nonunits_le (hσ x hx)) hx
    · rw [comap_comap]
      have hcomp : σ.toRingEquiv.toRingHom.comp (algebraMap K Ω) = algebraMap K Ω :=
        RingHom.ext σ.commutes
      rw [hcomp]
  have hstable : σ • A = A := by
    apply SetLike.ext
    intro x
    obtain ⟨y, rfl⟩ := σ.surjective x
    exact (smul_mem_pointwise_smul_iff (g := σ) (S := A) (x := y)).trans
      ((SetLike.ext_iff.mp he) y)
  refine ⟨σ, mem_inertiaSubgroupIn_of hstable hσ, fun x ↦ ?_⟩
  change ψ (ρ.liftNormal Ω (algebraMap L Ω x)) = _
  rw [AlgEquiv.commutes]
  exact τ.liftNormal_commutes Ω x

/-- Inertia lifts along a normal extension of fields. -/
theorem exists_mem_inertiaSubgroupIn_and_forall_apply_algebraMap_eq
    (K : Type u) [Field K] {L : Type u} [Field L] [Algebra K L]
    {Ω : Type u} [Field Ω] [Algebra K Ω] [Algebra L Ω] [IsScalarTower K L Ω] [Normal K Ω]
    (A₀ : ValuationSubring L) (τ : L ≃ₐ[K] L) (hτ : τ ∈ A₀.inertiaSubgroupIn K) :
    ∃ (A : ValuationSubring Ω) (σ : Ω ≃ₐ[K] Ω),
      A.comap (algebraMap L Ω) = A₀ ∧ σ ∈ A.inertiaSubgroupIn K ∧
        ∀ x : L, σ (algebraMap L Ω x) = algebraMap L Ω (τ x) := by
  obtain ⟨A, ha⟩ := exists_comap_eq (E := Ω) A₀
  obtain ⟨σ, hσ, he⟩ := exists_inertia_lift_at K A τ (ha.symm ▸ hτ)
  exact ⟨A, σ, ha, hσ, he⟩

end ValuationSubring

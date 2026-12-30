/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ClassFieldTheory.Algebra.NormalEmbeddingRange
public import Nyll.ClassFieldTheory.Algebra.Brauer.FiniteBaseChange
public import Nyll.ClassFieldTheory.Algebra.Brauer.FiniteRepresentative
public import Nyll.ClassFieldTheory.Algebra.Brauer.RelativeRestrictionKernel
public import Nyll.ClassFieldTheory.AlgebraicNumberTheory.SeparableClosureEmbedding
public import Nyll.ClassFieldTheory.LocalClassFieldTheory.Brauer.FiniteDegreeBound
public import Nyll.ClassFieldTheory.LocalClassFieldTheory.Brauer.UnramifiedAbsolute
public import Nyll.ClassFieldTheory.LocalClassFieldTheory.Brauer.UnramifiedRestriction
public import Nyll.ClassFieldTheory.LocalClassFieldTheory.Finite.LocalReciprocity.GaloisExtensionQuotient
public import Nyll.GaloisCohomology.Kummer.LiftedCyclicUnitsH2BaseChange
public import Nyll.GaloisCohomology.Topology.FiniteExtensionGalois
public import Nyll.ValuedFieldTheory.LocalField.NonarchimedeanLocalField.FiniteUnramifiedEquiv
public import Nyll.ValuedFieldTheory.LocalField.NonarchimedeanLocalField.SeparableNormValuation
public import Nyll.ClassFieldTheory.Algebra.Brauer.Restriction

/-! # Generation of the local Brauer group by unramified extensions -/

@[expose] public section

open scoped ValuativeRel
open CategoryTheory ClassFormation ClassFieldTower.Cohomology
open LocalClassFieldTheory TopRep ContinuousCohomology
open LocalFieldTheory LocalFieldTheory.IsNonarchimedeanLocalField Module RamificationTheory

noncomputable section

namespace ClassFieldTheory.Brauer

universe u v

variable (K : Type u) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]


noncomputable local instance embeddedStageSpectralNormedField
    (E : IntermediateField K (SeparableClosure K))
    [FiniteDimensional K E] :
    NontriviallyNormedField E :=
  finiteExtensionSpectralNormedField K E

noncomputable local instance embeddedStageSpectralValuativeRel
    (E : IntermediateField K (SeparableClosure K))
    [FiniteDimensional K E] :
    ValuativeRel E :=
  finiteExtensionSpectralValuativeRel K E

noncomputable local instance embeddedStageSpectralLocalField
    (E : IntermediateField K (SeparableClosure K))
    [FiniteDimensional K E] :
    IsNonarchimedeanLocalField E :=
  finiteExtensionSpectralIsNonarchimedeanLocalField K E

noncomputable local instance stageValuationHasExtension
    (E : IntermediateField K (SeparableClosure K))
    [FiniteDimensional K E] :
    Valuation.HasExtension (ValuativeRel.valuation K) (ValuativeRel.valuation E) :=
  finiteExtensionSpectralValuation_hasExtension K E

/-- The residue degree of a finite intermediate field of the separable closure. -/
def stageResidueFinrank (E : IntermediateField K (SeparableClosure K))
    [FiniteDimensional K E] : ℕ :=
  @Module.finrank 𝓀[K] 𝓀[E] _ _
    (IsLocalRing.ResidueField.instModule (R := 𝒪[K]) (S := 𝒪[E]))

/-- The residue degree of a finite intermediate field is positive. -/
theorem stageResidueFinrank_pos (E : IntermediateField K (SeparableClosure K))
    [FiniteDimensional K E] : 0 < stageResidueFinrank K E := by
  let : Module 𝓀[K] 𝓀[E] := IsLocalRing.ResidueField.instModule (R := 𝒪[K]) (S := 𝒪[E])
  exact Module.finrank_pos (R := 𝓀[K]) (M := 𝓀[E])

private def stageAbstractField (E : IntermediateField K (SeparableClosure K))
    [FiniteDimensional K E] :
    FiniteAbstractField Gal((SeparableClosure K)/K) where
  field := closedFixingSubgroup K (SeparableClosure K) E
  finite := by
    apply Nat.finite_of_card_ne_zero
    change (E.fixingSubgroup.subgroupOf (⊤ : Subgroup _)).index ≠ 0
    rw [show (E.fixingSubgroup.subgroupOf (⊤ : Subgroup _)).index =
        E.fixingSubgroup.index from Subgroup.relIndex_top_right _,
      ← IntermediateField.finrank_eq_fixingSubgroup_index (SeparableClosure K) E]
    exact (Module.finrank_pos : 0 < finrank K E).ne'

private theorem stageResidueFinrank_congr
    {E F : IntermediateField K (SeparableClosure K)}
    [FiniteDimensional K E] [FiniteDimensional K F] (h : E = F) :
    stageResidueFinrank K E = stageResidueFinrank K F := by
  subst F
  rfl

private theorem stageAbstractField_residueDegree
    (E : IntermediateField K (SeparableClosure K))
    [FiniteDimensional K E] :
    ((stageAbstractField K E).residueDegree (localResidueDatum K) : ℕ) =
      stageResidueFinrank K E := by
  let H := stageAbstractField K E
  let F := abstractFixedField K (SeparableClosure K) H.field
  let : FiniteDimensional K F :=
    abstractFixedField_finiteDimensional K (SeparableClosure K) H.field H.finite
  have hF : F = E := InfiniteGalois.fixedField_fixingSubgroup E
  have hf : (H.residueDegree (localResidueDatum K) : ℕ) = stageResidueFinrank K F :=
    localResidueDatum_residueDegree_eq_residueFinrank K H
  exact hf.trans (stageResidueFinrank_congr K hF)

private theorem residueDegree_multiple_of_fixes (E : IntermediateField K (SeparableClosure K))
    [FiniteDimensional K E] (σ : Gal((SeparableClosure K)/K))
    (hσ : σ ∈ E.fixingSubgroup) :
    ∃ z : ZHat, (localResidueDegree K σ).toAdd = stageResidueFinrank K E • z := by
  let D := localResidueDatum K
  let H := stageAbstractField K E
  let F := H.toFiniteResidueAbstractField D
  let s : F.field.toSubgroup := ⟨σ, hσ⟩
  have h := D.residueDegree_nsmul_normalizedDegree F s
  change ((H.residueDegree D : ℕ) • (D.normalizedDegree F s).toAdd) =
    (localResidueDegree K σ).toAdd at h
  rw [stageAbstractField_residueDegree K E] at h
  exact ⟨(D.normalizedDegree F s).toAdd, h.symm⟩

/-- An actual finite unramified field in the chosen closure is the canonical
unramified layer of the same degree. -/
theorem stage_eq_unramifiedBrauerStage (E : FiniteGaloisIntermediateField K (SeparableClosure K))
    [IsUnramifiedValuedExtension K E]
    (d : ℕ+) (hd : finrank K E = (d : ℕ)) : E = unramifiedBrauerStage K d := by
  apply FiniteGaloisIntermediateField.val_injective
  symm
  apply IntermediateField.eq_of_le_of_finrank_eq
  · rw [← InfiniteGalois.fixedField_fixingSubgroup (unramifiedBrauerStage K d).toIntermediateField,
      ← InfiniteGalois.fixedField_fixingSubgroup E.toIntermediateField]
    apply IntermediateField.fixedField_le
    intro σ hσ
    obtain ⟨z, hz⟩ := residueDegree_multiple_of_fixes K E σ hσ
    have hf : stageResidueFinrank K E = (d : ℕ) :=
      (unramifiedValuation_residue_finrank_eq_finrank K E).trans hd
    apply (localFiniteUnramifiedField_mem_fixingSubgroup_iff K d d.pos σ).mpr
    apply Multiplicative.ext
    change zHatReduction d d.pos (localResidueDegree K σ).toAdd = 0
    rw [hz, hf, map_nsmul, nsmul_eq_mul, ZMod.natCast_self, zero_mul]
  · exact (localFiniteUnramifiedField_finrank K d d.pos).trans hd.symm

private theorem stage_ramification_mul_residue (E : IntermediateField K (SeparableClosure K))
    [FiniteDimensional K E] :
    (𝓂[E] : Ideal 𝒪[E]).ramificationIdx 𝒪[K] * stageResidueFinrank K E = finrank K E := by
  let : Module.Finite 𝒪[K] 𝒪[E] := localCompleteDVF_integerRing_moduleFinite K E
  exact maximalIdeal_ramificationIdx_mul_residue_finrank_eq_finrank K E

private theorem stage_valuation_mapBaseUnits (E : IntermediateField K (SeparableClosure K))
    [FiniteDimensional K E] (a : Kˣ) :
    v E (Additive.ofMul (mapBaseUnitsToExtensionUnits K E a)) =
      ((𝓂[E] : Ideal 𝒪[E]).ramificationIdx 𝒪[K] : ℤ) * v K (Additive.ofMul a) := by
  let hc := localCompleteDVF_integerRing_isIntegralClosure K (↥E)
  exact @v_mapBaseUnitsToExtensionUnits_eq_ramificationIdx_mul K (↥E)
    _ _ _ _ _ _ _ _ _ _ _ _ hc a

section Compositum

variable (E : IntermediateField K (SeparableClosure K)) [FiniteDimensional K E]
    (M : FiniteGaloisIntermediateField K (SeparableClosure K))

/-- The actual compositum of a finite intermediate field and a finite Galois layer. -/
def compositumStage (E : IntermediateField K (SeparableClosure K))
    (M : FiniteGaloisIntermediateField K (SeparableClosure K)) :
    IntermediateField K (SeparableClosure K) :=
  E ⊔ M.toIntermediateField

local instance compositumStageFiniteDimensional :
    FiniteDimensional K (compositumStage K E M) :=
  inferInstanceAs (FiniteDimensional K ↥(E ⊔ M.toIntermediateField))

noncomputable local instance leftStageAlgebra : Algebra E (compositumStage K E M) :=
  (IntermediateField.inclusion
    (show E ≤ (compositumStage K E M) from le_sup_left)).toRingHom.toAlgebra

noncomputable local instance rightStageAlgebra : Algebra M (compositumStage K E M) :=
  (IntermediateField.inclusion
    (show M.toIntermediateField ≤ (compositumStage K E M) from le_sup_right)).toRingHom.toAlgebra

local instance leftStageScalarTower : IsScalarTower K E (compositumStage K E M) :=
  IsScalarTower.of_algebraMap_eq' rfl

local instance rightStageScalarTower : IsScalarTower K M (compositumStage K E M) :=
  IsScalarTower.of_algebraMap_eq' rfl

local instance leftStageFiniteDimensional : FiniteDimensional E (compositumStage K E M) :=
  FiniteDimensional.right K E (compositumStage K E M)

local instance rightStageFiniteDimensional : FiniteDimensional M (compositumStage K E M) :=
  FiniteDimensional.right K M (compositumStage K E M)

local instance leftStageIsGalois : IsGalois E (compositumStage K E M) := by
  let A : IntermediateField K (compositumStage K E M) :=
    E.restrict (show E ≤ (compositumStage K E M) from le_sup_left)
  let B : IntermediateField K (compositumStage K E M) :=
    M.toIntermediateField.restrict
      (show M.toIntermediateField ≤ (compositumStage K E M) from le_sup_right)
  let eA : E ≃ₐ[K] A := IntermediateField.restrictAlgEquiv le_sup_left
  let eB : M ≃ₐ[K] B := IntermediateField.restrictAlgEquiv le_sup_right
  let : FiniteDimensional K B := eB.toLinearEquiv.finiteDimensional
  let : IsGalois K B := eB.transfer_galois.mp inferInstance
  have hsup : B ⊔ A = ⊤ := by
    apply IntermediateField.lift_injective (compositumStage K E M)
    rw [IntermediateField.lift_sup, IntermediateField.lift_restrict,
      IntermediateField.lift_restrict, IntermediateField.lift_top, compositumStage]
    exact sup_comm _ _
  let : IsGalois A (compositumStage K E M) := IsGalois.sup_right B A hsup
  apply IsGalois.of_equiv_equiv (f := eA.symm.toRingEquiv)
    (g := RingEquiv.refl (compositumStage K E M))
  apply RingHom.ext
  intro a
  exact congrArg (fun b : A => (b : (compositumStage K E M))) (eA.apply_symm_apply a)

noncomputable local instance leftStageValuationHasExtension :
    Valuation.HasExtension (ValuativeRel.valuation E)
      (ValuativeRel.valuation (compositumStage K E M)) :=
  finiteExtensionSpectralValuation_hasExtension_of_tower K E (compositumStage K E M)

noncomputable local instance rightStageValuationHasExtension :
    Valuation.HasExtension (ValuativeRel.valuation M)
      (ValuativeRel.valuation (compositumStage K E M)) :=
  finiteExtensionSpectralValuation_hasExtension_of_tower K M (compositumStage K E M)

private def compositumRestriction : Gal((compositumStage K E M)/E) →* Gal(M/K) :=
  (AlgEquiv.restrictNormalHom (F := K) (K₁ := (compositumStage K E M)) M).comp
    (AlgEquiv.restrictScalarsHom K)

omit [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [FiniteDimensional K E] in
private theorem compositumRestriction_lift (σ : Gal((compositumStage K E M)/E)) :
    ∃ τ : Gal((SeparableClosure K)/K),
      (∀ x : compositumStage K E M, τ ((compositumStage K E M).val x) =
        (compositumStage K E M).val (σ x)) ∧
      τ ∈ E.fixingSubgroup ∧ finiteGaloisRestriction M τ = compositumRestriction K E M σ := by
  obtain ⟨τ, hτ⟩ := AlgebraicNumberTheory.exists_separableClosureEmbeddingComparisonAutomorphism
    (compositumStage K E M).val ((compositumStage K E M).val.comp (σ.restrictScalars K).toAlgHom)
  refine ⟨τ, hτ, ?_, ?_⟩
  · apply (IntermediateField.mem_fixingSubgroup_iff E τ).mpr
    intro x hx
    let y : E := ⟨x, hx⟩
    exact (hτ (algebraMap E (compositumStage K E M) y)).trans
      (congrArg (compositumStage K E M).val (σ.commutes y))
  · apply AlgEquiv.ext
    intro y
    apply M.toIntermediateField.val.injective
    let N := compositumStage K E M
    let a : N := algebraMap M N y
    change M.toIntermediateField.val (finiteGaloisRestriction M τ y) =
      M.toIntermediateField.val (compositumRestriction K E M σ y)
    calc
      _ = τ (M.toIntermediateField.val y) := finiteGaloisRestriction_commutes M τ y
      _ = N.val (σ a) := hτ a
      _ = _ := (congrArg N.val ((σ.restrictScalars K).restrictNormal_commutes M y)).symm

omit [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [FiniteDimensional K E] in
private theorem compositumRestriction_injective :
    Function.Injective (compositumRestriction K E M) := by
  apply (injective_iff_map_eq_one (compositumRestriction K E M)).mpr
  intro σ hσ
  obtain ⟨τ, hτ, hE, hM⟩ := compositumRestriction_lift K E M σ
  have hfixM : τ ∈ M.fixingSubgroup := by
    rw [← IntermediateField.restrictNormalHom_ker, MonoidHom.mem_ker]
    exact hM.trans hσ
  have hfix : τ ∈ (compositumStage K E M).fixingSubgroup := by
    rw [compositumStage, IntermediateField.fixingSubgroup_sup]
    exact ⟨hE, hfixM⟩
  apply AlgEquiv.ext
  intro x
  apply (compositumStage K E M).val.injective
  exact (hτ x).symm.trans
    ((IntermediateField.mem_fixingSubgroup_iff (compositumStage K E M) τ).mp hfix _ x.property)

private theorem compositum_finrank_dvd_of_stage_degree (d : ℕ+) (m : ℕ)
    (hdegree : m * stageResidueFinrank K E = (d : ℕ)) :
    finrank E (compositumStage K E (unramifiedBrauerStage K d)) ∣ m := by
  let M := unramifiedBrauerStage K d
  let N : IntermediateField K (SeparableClosure K) := compositumStage K E M
  let r := compositumRestriction K E M
  let : IsCyclic Gal(M/K) := isCyclic_galoisGroup_of_unramifiedValuation K M
  let : IsCyclic Gal(N/E) := isCyclic_of_injective r (compositumRestriction_injective K E M)
  obtain ⟨σ, hσ⟩ := IsCyclic.exists_generator (α := Gal(N/E))
  obtain ⟨τ, _, hE, hM⟩ := compositumRestriction_lift K E M σ
  obtain ⟨z, hz⟩ := residueDegree_multiple_of_fixes K E τ hE
  have hfix : τ ^ m ∈ M.fixingSubgroup := by
    apply (localFiniteUnramifiedField_mem_fixingSubgroup_iff K d d.pos (τ ^ m)).mpr
    apply Multiplicative.ext
    change zHatReduction d d.pos (localResidueDegree K (τ ^ m)).toAdd = 0
    rw [map_pow]
    change zHatReduction d d.pos (m • (localResidueDegree K τ).toAdd) = 0
    rw [hz, smul_smul, hdegree, map_nsmul, nsmul_eq_mul, ZMod.natCast_self, zero_mul]
  change τ ^ m ∈ M.toIntermediateField.fixingSubgroup at hfix
  rw [← IntermediateField.restrictNormalHom_ker, MonoidHom.mem_ker] at hfix
  change finiteGaloisRestriction M (τ ^ m) = 1 at hfix
  rw [map_pow, hM] at hfix
  have hpow : σ ^ m = 1 :=
    (compositumRestriction_injective K E M) (by rw [map_pow, map_one]; exact hfix)
  rw [← IsGalois.card_aut_eq_finrank E N, ← orderOf_eq_card_of_forall_mem_zpowers hσ]
  exact orderOf_dvd_of_pow_eq_one hpow

private noncomputable def valuationExtensionResidueFinrank (P Q : Type*)
    [Field P] [Field Q] [ValuativeRel P] [ValuativeRel Q] [Algebra P Q]
    [Valuation.HasExtension (ValuativeRel.valuation P) (ValuativeRel.valuation Q)] : ℕ :=
  @Module.finrank 𝓀[P] 𝓀[Q] _ _
    (IsLocalRing.ResidueField.instModule (R := 𝒪[P]) (S := 𝒪[Q]))

private theorem valuationExtensionResidueFinrank_pos (P Q : Type*)
    [Field P] [Field Q] [ValuativeRel P] [ValuativeRel Q] [Algebra P Q] [Finite 𝓀[Q]]
    [Valuation.HasExtension (ValuativeRel.valuation P) (ValuativeRel.valuation Q)] :
    0 < valuationExtensionResidueFinrank P Q :=
  Module.finrank_pos (R := 𝓀[P]) (M := 𝓀[Q])

private theorem residueFinrank_dvd_of_two_towers (P Q R S : Type*)
    [Field P] [Field Q] [Field R] [Field S]
    [ValuativeRel P] [ValuativeRel Q] [ValuativeRel R] [ValuativeRel S]
    [Algebra P Q] [Algebra P R] [Algebra P S] [Algebra Q S] [Algebra R S]
    [IsScalarTower P Q S] [IsScalarTower P R S]
    [Valuation.HasExtension (ValuativeRel.valuation P) (ValuativeRel.valuation Q)]
    [Valuation.HasExtension (ValuativeRel.valuation P) (ValuativeRel.valuation R)]
    [Valuation.HasExtension (ValuativeRel.valuation P) (ValuativeRel.valuation S)]
    [Valuation.HasExtension (ValuativeRel.valuation Q) (ValuativeRel.valuation S)]
    [Valuation.HasExtension (ValuativeRel.valuation R) (ValuativeRel.valuation S)]
    (m d : ℕ) (hq : 0 < valuationExtensionResidueFinrank P Q)
    (hd : m * valuationExtensionResidueFinrank P Q = d)
    (hR : valuationExtensionResidueFinrank P R = d) :
    m ∣ valuationExtensionResidueFinrank Q S := by
  let : IsScalarTower 𝓀[P] 𝓀[Q] 𝓀[S] := residueField_isScalarTower_of_valuationExtension P Q S
  let : IsScalarTower 𝓀[P] 𝓀[R] 𝓀[S] := residueField_isScalarTower_of_valuationExtension P R S
  have hdiv : valuationExtensionResidueFinrank P R ∣ valuationExtensionResidueFinrank P S :=
    Module.finrank_dvd_finrank_right 𝓀[P] 𝓀[R] 𝓀[S]
  have hmul : valuationExtensionResidueFinrank P Q * valuationExtensionResidueFinrank Q S =
      valuationExtensionResidueFinrank P S := Module.finrank_mul_finrank 𝓀[P] 𝓀[Q] 𝓀[S]
  rw [hR, ← hmul, ← hd, mul_comm m] at hdiv
  exact Nat.dvd_of_mul_dvd_mul_left hq hdiv

private theorem eq_one_and_degree_of_bounds {r t n m : ℕ}
    (hr : 0 < r) (hn : 0 < n) (hmin : m ≤ r) (hmax : n ≤ m) (htr : t * r = n) :
    t = 1 ∧ n = m := by
  have hle : r ≤ n := Nat.le_of_dvd hn ⟨t, htr.symm.trans (mul_comm t r)⟩
  have heq : n = r := le_antisymm (hmax.trans hmin) hle
  refine ⟨Nat.eq_of_mul_eq_mul_right hr ?_, le_antisymm hmax (hmin.trans hle)⟩
  exact htr.trans (heq.trans (one_mul r).symm)

private theorem valuationExtension_unramified_of_degree_bounds (P Q : Type*)
    [Field P] [Field Q] [ValuativeRel P] [ValuativeRel Q] [Algebra P Q]
    [TopologicalSpace P] [TopologicalSpace Q]
    [IsNonarchimedeanLocalField P] [IsNonarchimedeanLocalField Q]
    [FiniteDimensional P Q]
    [Valuation.HasExtension (ValuativeRel.valuation P) (ValuativeRel.valuation Q)]
    [Module.Finite 𝒪[P] 𝒪[Q]]
    (m : ℕ) (hmin : m ≤ valuationExtensionResidueFinrank P Q)
    (hmax : finrank P Q ≤ m) :
    IsUnramifiedValuedExtension P Q ∧ finrank P Q = m := by
  let r := valuationExtensionResidueFinrank P Q
  let t := (𝓂[Q] : Ideal 𝒪[Q]).ramificationIdx 𝒪[P]
  have htr : t * r = finrank P Q :=
    maximalIdeal_ramificationIdx_mul_residue_finrank_eq_finrank P Q
  have hr : 0 < r := Module.finrank_pos (R := 𝓀[P]) (M := 𝓀[Q])
  obtain ⟨ht, hf⟩ := eq_one_and_degree_of_bounds hr Module.finrank_pos hmin hmax htr
  exact ⟨⟨ht⟩, hf⟩

/-- The integers of the compositum form a finite integral closure over the left field. -/
theorem compositum_integerRingData :
    let N : IntermediateField K (SeparableClosure K) := compositumStage K E M
    IsIntegralClosure 𝒪[N] 𝒪[E] N ∧ Module.Finite 𝒪[E] 𝒪[N] := by
  intro N
  exact ⟨localCompleteDVF_integerRing_isIntegralClosure E N,
    localCompleteDVF_integerRing_moduleFinite E N⟩

/-- Base change removes the residue degree of the left field from an unramified layer. -/
theorem compositum_isUnramified_and_finrank (d : ℕ+) (m : ℕ)
    (hdegree : m * stageResidueFinrank K E = (d : ℕ)) :
    IsUnramifiedValuedExtension E (compositumStage K E (unramifiedBrauerStage K d)) ∧
      finrank E (compositumStage K E (unramifiedBrauerStage K d)) = m := by
  let M := unramifiedBrauerStage K d
  let N : IntermediateField K (SeparableClosure K) := compositumStage K E M
  let : Algebra E N := leftStageAlgebra K E M
  let : Algebra M N := rightStageAlgebra K E M
  let : IsScalarTower K E N := leftStageScalarTower K E M
  let : IsScalarTower K M N := rightStageScalarTower K E M
  let : Valuation.HasExtension (ValuativeRel.valuation E) (ValuativeRel.valuation N) :=
    leftStageValuationHasExtension K E M
  let : Valuation.HasExtension (ValuativeRel.valuation M) (ValuativeRel.valuation N) :=
    rightStageValuationHasExtension K E M
  let : Valuation.HasExtension (ValuativeRel.valuation K) (ValuativeRel.valuation N) :=
    finiteExtensionSpectralValuation_hasExtension K N
  let : Valuation.HasExtension (ValuativeRel.valuation K) (ValuativeRel.valuation E) :=
    finiteExtensionSpectralValuation_hasExtension K E
  let : Valuation.HasExtension (ValuativeRel.valuation K) (ValuativeRel.valuation M) :=
    finiteExtensionSpectralValuation_hasExtension K M
  let r := valuationExtensionResidueFinrank E N
  have hm : valuationExtensionResidueFinrank K M = (d : ℕ) :=
    localFiniteUnramifiedField_residue_finrank K d d.pos
  have hres' : m ∣ r := residueFinrank_dvd_of_two_towers K E M N m d
    (stageResidueFinrank_pos K E) hdegree hm
  let : Module.Finite 𝒪[E] 𝒪[N] := (compositum_integerRingData K E M).2
  have hmin : m ≤ r := Nat.le_of_dvd (valuationExtensionResidueFinrank_pos E N) hres'
  have hmpos : 0 < m := Nat.pos_of_ne_zero fun hm0 => by
    rw [hm0, zero_mul] at hdegree
    exact d.pos.ne' hdegree.symm
  have hmax : finrank E N ≤ m :=
    Nat.le_of_dvd hmpos (compositum_finrank_dvd_of_stage_degree K E d m hdegree)
  exact valuationExtension_unramified_of_degree_bounds E N m hmin hmax

private theorem compositum_base_unit_mem_norm (d : ℕ+)
    (hd : (d : ℕ) = finrank K E) (a : Kˣ) :
    mapBaseUnitsToExtensionUnits K E a ∈
      localNormSubgroup E (compositumStage K E (unramifiedBrauerStage K d)) := by
  let M := unramifiedBrauerStage K d
  let N : IntermediateField K (SeparableClosure K) := compositumStage K E M
  let e := (𝓂[E] : Ideal 𝒪[E]).ramificationIdx 𝒪[K]
  have hdegree : e * stageResidueFinrank K E = (d : ℕ) :=
    (stage_ramification_mul_residue K E).trans hd.symm
  let : IsUnramifiedValuedExtension E N := (compositum_isUnramified_and_finrank K E d e hdegree).1
  let : IsIntegralClosure 𝒪[N] 𝒪[E] N := (compositum_integerRingData K E M).1
  change mapBaseUnitsToExtensionUnits K E a ∈ localNormSubgroup E N
  rw [mem_normSubgroup_unramifiedValuation_iff_finrank_dvd_valuation_of_isIntegralClosure E N]
  change (finrank E N : ℤ) ∣ valuationMap E (Additive.ofMul (mapBaseUnitsToExtensionUnits K E a))
  rw [valuationMap_apply, stage_valuation_mapBaseUnits K E a]
  exact dvd_mul_of_dvd_left
    (Int.natCast_dvd_natCast.mpr (compositum_finrank_dvd_of_stage_degree K E d e hdegree)) _

private theorem compositum_carry_restriction_eq_zero (d : ℕ+)
    (hd : (d : ℕ) = finrank K E) (a : Kˣ) :
    let M := unramifiedBrauerStage K d
    let N : IntermediateField K (SeparableClosure K) := compositumStage K E M
    let _ : Algebra M N := rightStageAlgebra K E M
    let _ : IsScalarTower K M N := rightStageScalarTower K E M
    liftedFiniteGaloisTowerUnitsH2Restriction K E N
      (liftedFiniteGaloisTowerUnitsH2Inflation K M N
        (unramifiedClass K M (Additive.ofMul a))) = 0 := by
  intro M N _ _
  let : IsCyclic Gal(M/K) := isCyclic_galoisGroup_of_unramifiedValuation K M
  let : IsCyclic Gal(N/E) := isCyclic_of_injective (compositumRestriction K E M)
    (compositumRestriction_injective K E M)
  obtain ⟨b, hb⟩ := compositum_base_unit_mem_norm K E d hd a
  rw [unramifiedClass_apply]
  exact liftedCyclicBaseUnitH2Class_inflation_restriction_eq_zero_of_norm K M E N
    (arithmeticFrobeniusOfUnramifiedValuation K M)
    (arithmeticFrobeniusOfUnramifiedValuation_generates K M) a (b : N) (congrArg Units.val hb)

private theorem exists_relative_generator_with_unramified_inflation
    (E : FiniteGaloisIntermediateField K (SeparableClosure K)) :
    ∃ b : groupCohomology (liftedGaloisUnitsRep K E) 2,
      addOrderOf b = finrank K E ∧
        finiteInflation E ((continuousRelativeUnitsH2Equiv K E).symm b) ∈ unramifiedBr K := by
  let d : ℕ+ := ⟨finrank K E, Module.finrank_pos⟩
  let M := unramifiedBrauerStage K d
  let N : FiniteGaloisIntermediateField K (SeparableClosure K) := E ⊔ M
  let E₀ := E.toIntermediateField
  let : Algebra E N := leftStageAlgebra K E₀ M
  let : Algebra M N := rightStageAlgebra K E₀ M
  let : IsScalarTower K E N := leftStageScalarTower K E₀ M
  let : IsScalarTower K M N := rightStageScalarTower K E₀ M
  let a := integerRingUniformizerFieldUnit K
  let c := unramifiedClass K M (Additive.ofMul a)
  let f := liftedFiniteGaloisTowerUnitsH2Inflation K E N
  let g := liftedFiniteGaloisTowerUnitsH2Inflation K M N
  let r := liftedFiniteGaloisTowerUnitsH2Restriction K E N
  have hc : r (g c) = 0 := compositum_carry_restriction_eq_zero K E d rfl a
  obtain ⟨b, hb⟩ := liftedFiniteGaloisTowerUnitsH2Restriction_ker_le_inflation_range K E N hc
  have horderC : addOrderOf c = (d : ℕ) := by
    let : Fact (0 < (1 : ℚ)) := ⟨zero_lt_one⟩
    have hcvalue : unramifiedInvariant K M c = ((1 : ℚ) / (d : ℕ) : ℚ) := by
      rw [show c = unramifiedClass K M
        (Additive.ofMul (integerRingUniformizerFieldUnit K)) from rfl,
        unramifiedInvariant_uniformizer, localFiniteUnramifiedField_finrank K d d.pos]
    calc
      addOrderOf c = addOrderOf (unramifiedInvariant K M c) :=
        (addOrderOf_injective (unramifiedInvariant K M) (unramifiedInvariant_injective K M) c).symm
      _ = (d : ℕ) := by rw [hcvalue, AddCircle.addOrderOf_period_div d.pos]
  have horderB : addOrderOf b = (d : ℕ) := by
    calc
      addOrderOf b = addOrderOf (f.hom b) :=
        (addOrderOf_injective f.hom.toAddMonoidHom
          (liftedFiniteGaloisTowerUnitsH2Inflation_injective K E N) b).symm
      _ = addOrderOf (g.hom c) := congrArg addOrderOf hb
      _ = addOrderOf c :=
        addOrderOf_injective g.hom.toAddMonoidHom
          (liftedFiniteGaloisTowerUnitsH2Inflation_injective K M N) c
      _ = (d : ℕ) := horderC
  let eE := continuousRelativeUnitsH2Equiv K E
  let eM := continuousRelativeUnitsH2Equiv K M
  let eT := continuousRelativeUnitsH2Equiv K N
  let bE : relativeBr E := eE.symm b
  let cM : relativeBr M := eM.symm c
  have hmap : relativeInflation K E N bE = relativeInflation K M N cM := by
    have hE := (continuousRelativeUnitsH2Equiv_inflation K E N bE).trans
      (congrArg f.hom (eE.apply_symm_apply b))
    have hM := (continuousRelativeUnitsH2Equiv_inflation K M N cM).trans
      (congrArg g.hom (eM.apply_symm_apply c))
    exact eT.injective (hE.trans (hb.trans hM.symm))
  refine ⟨b, horderB, (mem_unramifiedBr_iff K _).mpr ⟨d, cM, ?_⟩⟩
  exact (finiteInflation_tower M N (fun _ => rfl) cM).symm.trans <|
    (congrArg (finiteInflation N) hmap.symm).trans (finiteInflation_tower E N (fun _ => rfl) bE)

private theorem finiteInflation_mem_unramifiedBr
    (E : FiniteGaloisIntermediateField K (SeparableClosure K)) (x : relativeBr E) :
    finiteInflation E x ∈ unramifiedBr K := by
  let eE := continuousRelativeUnitsH2Equiv K E
  obtain ⟨b, horderB, hgen⟩ := exists_relative_generator_with_unramified_inflation K E
  obtain ⟨hFinite, hBound⟩ := finiteLocalUnitsH2_finite_card_le K E
  let : Finite (groupCohomology (liftedGaloisUnitsRep K E) 2) := hFinite
  let S := AddSubgroup.zmultiples b
  have hcard : Nat.card (groupCohomology (liftedGaloisUnitsRep K E) 2) ≤ Nat.card S := by
    rw [show Nat.card S = addOrderOf b from Nat.card_zmultiples b, horderB]
    exact hBound
  have hxS : eE x ∈ S := by
    rw [S.eq_top_of_le_card hcard]
    exact AddSubgroup.mem_top _
  obtain ⟨m, hm⟩ := hxS
  have hx : x = m • eE.symm b := by
    apply eE.injective
    rw [map_zsmul, eE.apply_symm_apply]
    exact hm.symm
  rw [hx, map_zsmul]
  exact (unramifiedBr K).zsmul_mem hgen m

end Compositum

/-- Every continuous local Brauer class comes from a finite unramified extension. -/
theorem unramifiedBr_eq_top : unramifiedBr K = ⊤ := by
  apply eq_top_iff.mpr
  intro x _
  obtain ⟨E, y, hy⟩ := exists_finiteInflation_eq x
  rw [← hy]
  exact finiteInflation_mem_unramifiedBr K E y

end ClassFieldTheory.Brauer

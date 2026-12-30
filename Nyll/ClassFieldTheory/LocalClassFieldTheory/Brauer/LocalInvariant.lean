/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ClassFieldTheory.LocalClassFieldTheory.Brauer.EmbeddedRestriction

/-! # The local cohomological Brauer invariant -/

@[expose] public section

open scoped ValuativeRel
open CategoryTheory ClassFormation ClassFieldTower.Cohomology
open LocalClassFieldTheory TopRep ContinuousCohomology
open LocalFieldTheory LocalFieldTheory.IsNonarchimedeanLocalField Module RamificationTheory

noncomputable section

namespace ClassFieldTheory.Brauer

universe u v

variable (K : Type u) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

attribute [local instance] embeddedStageSpectralNormedField embeddedStageSpectralValuativeRel
  embeddedStageSpectralLocalField stageValuationHasExtension

private theorem relativeInflationOfEmbedding_factor
    {B N : Type u} [Field B] [Field N] [Algebra B N] [FiniteDimensional B N] [IsGalois B N]
    (F : FiniteGaloisIntermediateField B (SeparableClosure B))
    [Algebra N (↥F.toIntermediateField)] [IsScalarTower B N (↥F.toIntermediateField)]
    (i : N →ₐ[B] SeparableClosure B)
    (h : ∀ x : N, (algebraMap N (↥F.toIntermediateField) x).val = i x)
    (x : continuousCohomology 2 (galoisUnitsRep B N)) :
    relativeInflationOfEmbedding i x =
      finiteInflation F (relativeInflation B N (↥F.toIntermediateField) x) := by
  let t := finiteRelativeRestriction B N (↥F.toIntermediateField)
  let r := embeddedGaloisRestriction (B := B) i
  let g := finiteGaloisRestriction F
  have hg (σ : Gal(SeparableClosure B/B)) : t (g σ) = r σ := by
    apply AlgEquiv.ext
    intro a
    apply i.injective
    calc
      i (t (g σ) a) = F.toIntermediateField.val
          (algebraMap N (↥F.toIntermediateField) (t (g σ) a)) := (h _).symm
      _ = F.toIntermediateField.val (g σ (algebraMap N (↥F.toIntermediateField) a)) :=
        congrArg F.toIntermediateField.val ((g σ).restrictNormal_commutes N a)
      _ = σ (i a) := (finiteGaloisRestriction_commutes F σ _).trans (congrArg σ (h a))
      _ = i (r σ a) := (embeddedGaloisRestriction_commutes i σ a).symm
  exact (transportCohomology_comp_apply t g r
    (algebraMap N (↥F.toIntermediateField)) F.toIntermediateField.val.toRingHom i.toRingHom
    (fun σ a => σ.restrictNormal_commutes N a) (finiteGaloisRestriction_commutes F)
    (embeddedGaloisRestriction_commutes i) hg h x).symm

/-- The canonical inclusion of the unramified subgroup is an isomorphism. -/
def unramifiedBrSubtypeEquiv : unramifiedBr K ≃+ Br K :=
  AddEquiv.ofBijective (unramifiedBr K).subtype
    ⟨Subtype.val_injective, fun x =>
      ⟨⟨x, (unramifiedBr_eq_top K).symm ▸ AddSubgroup.mem_top x⟩, rfl⟩⟩

/-- The arithmetic invariant identifies the full cohomological Brauer group
of a nonarchimedean local field with `ℚ/ℤ`. -/
def localBrauerInvariantEquiv : Br K ≃+ AddCircle (1 : ℚ) :=
  (unramifiedBrSubtypeEquiv K).symm.trans (unramifiedBrauerInvariantEquiv K)

/-- The arithmetic invariant as an additive homomorphism on absolute degree two. -/
def localBrauerInvariant : Br K →+ AddCircle (1 : ℚ) :=
  (localBrauerInvariantEquiv K).toAddMonoidHom

/-- The Brauer group of a local field is divisible. -/
theorem localBrauer_nsmul_surjective (n : ℕ) (hn : 0 < n) :
    Function.Surjective (fun x : Br K => n • x) := by
  let e := localBrauerInvariantEquiv K
  intro x
  obtain ⟨q, hq⟩ := QuotientAddGroup.mk_surjective (e x)
  refine ⟨e.symm ((q / (n : ℚ) : ℚ) : AddCircle (1 : ℚ)), e.injective ?_⟩
  rw [map_nsmul, AddEquiv.apply_symm_apply, ← AddCircle.coe_nsmul, nsmul_eq_mul]
  have hnq : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have h := show (n : ℚ) * (q / (n : ℚ)) = q from by field_simp
  exact (congrArg (fun r : ℚ => (r : AddCircle (1 : ℚ))) h).trans hq

private theorem localBrauerInvariant_of_mem (z : unramifiedBr K) :
    localBrauerInvariant K z.val = unramifiedBrauerInvariant K z :=
  congrArg (unramifiedBrauerInvariant K) ((unramifiedBrSubtypeEquiv K).symm_apply_apply z)

/-- The full invariant has the original finite-layer arithmetic evaluation. -/
@[simp] theorem localBrauerInvariant_finiteInflation (d : ℕ+)
    (x : relativeBr (unramifiedBrauerStage K d)) :
    localBrauerInvariant K (finiteInflation (unramifiedBrauerStage K d) x) =
      unramifiedBrauerStageInvariant K d x :=
  (localBrauerInvariant_of_mem K (unramifiedBrauerInflation K d x)).trans
    (unramifiedBrauerInvariant_inflation K d x)

/-- An arbitrary finite unramified stage in the separable closure uses its
original relative invariant under actual inflation. -/
theorem localBrauerInvariant_finiteInflation_of_unramified
    (E : FiniteGaloisIntermediateField K (SeparableClosure K))
    [IsUnramifiedValuedExtension K E] (x : relativeBr E) :
    localBrauerInvariant K (finiteInflation E x) = unramifiedContinuousInvariant K E x := by
  have h (d : ℕ+) (hd : finrank K E = (d : ℕ)) :
      localBrauerInvariant K (finiteInflation E x) = unramifiedContinuousInvariant K E x := by
    have hE := stage_eq_unramifiedBrauerStage K E d hd
    subst E
    exact localBrauerInvariant_finiteInflation K d x
  exact h ⟨finrank K E, Module.finrank_pos⟩ rfl

/-- Arithmetic Frobenius paired with a DVR uniformizer gives `1 / d`. -/
theorem localBrauerInvariant_uniformizer (d : ℕ+) :
    localBrauerInvariant K (finiteInflation (unramifiedBrauerStage K d)
      (unramifiedContinuousClass K (localFiniteUnramifiedField K d d.pos)
        (Additive.ofMul (integerRingUniformizerFieldUnit K)))) = ((1 : ℚ) / (d : ℕ) : ℚ) := by
  rw [localBrauerInvariant_finiteInflation]
  change unramifiedContinuousInvariant K (localFiniteUnramifiedField K d d.pos) _ = _
  rw [unramifiedContinuousInvariant_uniformizer, localFiniteUnramifiedField_finrank]

omit [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
private theorem localBrauerInvariant_inflation_of_unramified_embedding
    {B N : Type u} [Field B] [Field N] [Algebra B N]
    [ValuativeRel B] [TopologicalSpace B] [IsNonarchimedeanLocalField B]
    [ValuativeRel N] [UniformSpace N] [IsUniformAddGroup N] [IsNonarchimedeanLocalField N]
    [FiniteDimensional B N] [IsGalois B N]
    [Valuation.HasExtension (ValuativeRel.valuation B) (ValuativeRel.valuation N)]
    [IsUnramifiedValuedExtension B N]
    (i : N →ₐ[B] SeparableClosure B) (a : continuousCohomology 2 (galoisUnitsRep B N)) :
    localBrauerInvariant B (relativeInflationOfEmbedding i a) =
      unramifiedContinuousInvariant B N a := by
  let F := i.finiteGaloisFieldRange
  let e : N ≃ₐ[B] ↥F.toIntermediateField := i.equivFieldRange
  let aNF : Algebra N (↥F.toIntermediateField) := e.toRingHom.toAlgebra
  let : Algebra N (↥F.toIntermediateField) := aNF
  let : IsScalarTower B N (↥F.toIntermediateField) :=
    IsScalarTower.of_algebraMap_eq (fun x => (e.commutes x).symm)
  let : FiniteDimensional N (↥F.toIntermediateField) :=
    Module.Finite.of_surjective (Algebra.linearMap N _) e.surjective
  let : IsUnramifiedValuedExtension B F :=
    ClassFieldTower.Martinet.Shafarevich.isUnramifiedValuedExtension_of_algEquiv B F N e.symm
  let z := relativeInflation B N (↥F.toIntermediateField) a
  have hf := relativeInflationOfEmbedding_factor F i (fun _ => rfl) a
  have hF := localBrauerInvariant_finiteInflation_of_unramified B F z
  have hN := unramifiedContinuousInvariant_inflation B N F a
  exact (congrArg (localBrauerInvariant B) hf).trans (hF.trans hN)

section RestrictionNormalization

attribute [local instance] compositumStageFiniteDimensional stageSeparableClosureAlgebra
attribute [local instance] leftStageAlgebra rightStageAlgebra
attribute [local instance] leftStageScalarTower rightStageScalarTower
attribute [local instance] leftStageFiniteDimensional rightStageFiniteDimensional leftStageIsGalois
attribute [local instance] leftStageValuationHasExtension rightStageValuationHasExtension

private theorem embeddedStage_integerRingData
    (E : IntermediateField K (SeparableClosure K)) [FiniteDimensional K E] :
    IsIntegralClosure 𝒪[E] 𝒪[K] E ∧ Module.Finite 𝒪[K] 𝒪[E] :=
  ⟨localCompleteDVF_integerRing_isIntegralClosure K E,
    localCompleteDVF_integerRing_moduleFinite K E⟩

private theorem unramifiedCompositum_degree
    (E : IntermediateField K (SeparableClosure K)) [FiniteDimensional K E]
    (m : ℕ+) (d : ℕ) (hm : d * stageResidueFinrank K E = (m : ℕ)) :
    let M := unramifiedBrauerStage K m
    let N := compositumStage K E M
    finrank K M = stageResidueFinrank K E * finrank E N := by
  intro M N
  have hM : finrank K M = (m : ℕ) := localFiniteUnramifiedField_finrank K m m.pos
  have hN : finrank E N = d := (compositum_isUnramified_and_finrank K E m d hm).2
  exact hM.trans (hm.symm.trans ((mul_comm d (stageResidueFinrank K E)).trans
    (congrArg (stageResidueFinrank K E * ·) hN.symm)))

private theorem unramifiedInvariant_compositum_restriction
    (E : IntermediateField K (SeparableClosure K)) [FiniteDimensional K E]
    (m : ℕ+) (d : ℕ) (hm : d * stageResidueFinrank K E = (m : ℕ))
    (x : relativeBr (unramifiedBrauerStage K m)) :
    let M := unramifiedBrauerStage K m
    let N := compositumStage K E M
    let _ : Algebra (↥M.toIntermediateField) N := rightStageAlgebra K E M
    let _ : IsScalarTower K (↥M.toIntermediateField) N := rightStageScalarTower K E M
    let _ : IsUnramifiedValuedExtension E N := (compositum_isUnramified_and_finrank K E m d hm).1
    unramifiedContinuousInvariant E N (relativeBaseRestriction K E N (relativeInflation K M N x)) =
        finrank K E • unramifiedContinuousInvariant K M x := by
  intro M N rightAlgebra rightTower unramified
  let : Valuation.HasExtension (ValuativeRel.valuation (↥M.toIntermediateField))
      (ValuativeRel.valuation N) := rightStageValuationHasExtension K E M
  let hKE := embeddedStage_integerRingData K E
  let hEN := compositum_integerRingData K E M
  let := hKE.1
  let := hKE.2
  let := hEN.1
  let := hEN.2
  let := IsLocalRing.ResidueField.instModule (R := 𝒪[K]) (S := 𝒪[E])
  have hdegree := unramifiedCompositum_degree K E m d hm
  exact unramifiedContinuousInvariant_tower_restriction K (↥E)
    (↥M.toIntermediateField) (↥N) hdegree x

private theorem localBrauerInvariant_compositum_restriction
    (E : IntermediateField K (SeparableClosure K)) [FiniteDimensional K E]
    (j : (SeparableClosure K) ≃ₐ[E] SeparableClosure E)
    (m : ℕ+) (d : ℕ) (hm : d * stageResidueFinrank K E = (m : ℕ))
    (x : relativeBr (unramifiedBrauerStage K m)) :
    let M := unramifiedBrauerStage K m
    let N := compositumStage K E M
    let _ : Algebra (↥M.toIntermediateField) N := rightStageAlgebra K E M
    let _ : IsScalarTower K (↥M.toIntermediateField) N := rightStageScalarTower K E M
    localBrauerInvariant E (relativeInflationOfEmbedding (compositumClosureEmbedding K E M j)
      (relativeBaseRestriction K E N (relativeInflation K M N x))) =
        finrank K E • unramifiedContinuousInvariant K M x := by
  intro M N rightAlgebra rightTower
  let : IsUnramifiedValuedExtension E N := (compositum_isUnramified_and_finrank K E m d hm).1
  let i := compositumClosureEmbedding K E M j
  let a := relativeBaseRestriction K E N (relativeInflation K M N x)
  have hInflation := localBrauerInvariant_inflation_of_unramified_embedding i a
  have hRestriction := unramifiedInvariant_compositum_restriction K E m d hm x
  exact hInflation.trans hRestriction

private theorem localBrauerInvariant_embeddedRestriction_unramifiedStage
    (E : IntermediateField K (SeparableClosure K)) [FiniteDimensional K E]
    (j : (SeparableClosure K) ≃ₐ[E] SeparableClosure E)
    (m : ℕ+) (d : ℕ) (hm : d * stageResidueFinrank K E = (m : ℕ))
    (x : relativeBr (unramifiedBrauerStage K m)) :
    localBrauerInvariant E (embeddedAbsoluteBrRestriction K E j
      (finiteInflation (unramifiedBrauerStage K m) x)) =
        finrank K E • localBrauerInvariant K (finiteInflation (unramifiedBrauerStage K m) x) := by
  have hsquare := embeddedAbsoluteBrRestriction_unramifiedStage_compositum K E j m x
  have hrestriction := localBrauerInvariant_compositum_restriction K E j m d hm x
  have hfinite := localBrauerInvariant_finiteInflation K m x
  exact (congrArg (localBrauerInvariant E) hsquare).trans
    (hrestriction.trans (congrArg (finrank K E • ·) hfinite.symm))

/-- The actual restriction along a chosen comparison of separable closures
for an embedded finite separable extension multiplies the arithmetic invariant
by the finite field degree. -/
theorem localBrauerInvariant_embeddedRestriction
    (E : IntermediateField K (SeparableClosure K)) [FiniteDimensional K E]
    (j : (SeparableClosure K) ≃ₐ[E] SeparableClosure E) (x : Br K) :
    localBrauerInvariant E (embeddedAbsoluteBrRestriction K E j x) =
      finrank K E • localBrauerInvariant K x := by
  have hx : x ∈ unramifiedBr K := (unramifiedBr_eq_top K).symm ▸ AddSubgroup.mem_top x
  obtain ⟨d, y, hy⟩ := (mem_unramifiedBr_iff K x).mp hx
  let f := stageResidueFinrank K E
  let m : ℕ+ := ⟨(d : ℕ) * f, Nat.mul_pos d.pos (stageResidueFinrank_pos K E)⟩
  let U := unramifiedBrauerStage K d
  let M := unramifiedBrauerStage K m
  have hle := unramifiedBrauerStage_le K (d := d) (e := m) (dvd_mul_right (d : ℕ) f)
  let : Algebra U M := (IntermediateField.inclusion hle).toRingHom.toAlgebra
  let : IsScalarTower K U M := IsScalarTower.of_algebraMap_eq' rfl
  have hM := (finiteInflation_tower U M (fun _ => rfl) y).trans hy
  rw [← hM]
  exact localBrauerInvariant_embeddedRestriction_unramifiedStage K E j m (d : ℕ) rfl
    (relativeInflation K U M y)

/-- On a finite embedded separable extension, the restriction kernel is exactly
the classes whose invariant is killed by the extension degree. -/
theorem embeddedAbsoluteBrRestriction_eq_zero_iff
    (E : IntermediateField K (SeparableClosure K)) [FiniteDimensional K E]
    (j : (SeparableClosure K) ≃ₐ[E] SeparableClosure E) (x : Br K) :
    embeddedAbsoluteBrRestriction K E j x = 0 ↔ finrank K E • localBrauerInvariant K x = 0 := by
  rw [← localBrauerInvariant_embeddedRestriction]
  exact ⟨fun h => h ▸ map_zero _,
    fun h => (localBrauerInvariantEquiv E).injective (h.trans (map_zero _).symm)⟩

end RestrictionNormalization

end ClassFieldTheory.Brauer

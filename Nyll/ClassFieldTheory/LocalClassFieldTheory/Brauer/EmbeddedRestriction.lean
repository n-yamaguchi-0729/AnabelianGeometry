/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ClassFieldTheory.LocalClassFieldTheory.Brauer.UnramifiedGeneration

/-! # Brauer restriction through an embedded compositum -/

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

private theorem comp_additive_apply {X Y Z : TopModuleCat.{u} ℤ}
    {f : X ⟶ Y} {g : Y ⟶ Z} {h : X ⟶ Z} (he : h = f ≫ g) (x : X) :
    g.hom.toLinearMap.toAddMonoidHom (f.hom.toLinearMap.toAddMonoidHom x) =
      h.hom.toLinearMap.toAddMonoidHom x :=
  (ConcreteCategory.congr_hom he x).symm

/-- Two equivariant transports of field-unit cohomology compose along
their original coefficient maps and Galois homomorphisms. -/
theorem transportCohomology_comp_apply
    {A B C P Q R : Type u} [Field A] [Field B] [Field C] [Field P] [Field Q] [Field R]
    [algebraAP : Algebra A P] [algebraBQ : Algebra B Q] [algebraCR : Algebra C R]
    (r : Gal(Q/B) →ₜ* Gal(P/A)) (s : Gal(R/C) →ₜ* Gal(Q/B)) (t : Gal(R/C) →ₜ* Gal(P/A))
    (j : P →+* Q) (i : Q →+* R) (d : P →+* R)
    (hr : ∀ (σ : Gal(Q/B)) (x : P), j (r σ x) = σ (j x))
    (hs : ∀ (σ : Gal(R/C)) (x : Q), i (s σ x) = σ (i x))
    (ht : ∀ (σ : Gal(R/C)) (x : P), d (t σ x) = σ (d x))
    (hg : ∀ σ, r (s σ) = t σ) (hf : ∀ x, i (j x) = d x)
    (x : continuousCohomology 2 (galoisUnitsRep A P)) :
    transportCohomology 2 s i hs (transportCohomology 2 r j hr x) =
      transportCohomology 2 t d ht x :=
  comp_additive_apply (galoisUnitsCohomologyMap_comp r s t j i d hr hs ht hg hf) x

omit [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
private theorem restrictOfEmbedding_finiteInflation_eq_transport
    {B : Type u} [Field B] (M : FiniteGaloisIntermediateField K (SeparableClosure K))
    (r : Gal(SeparableClosure B/B) →ₜ* Gal(SeparableClosure K/K))
    (i : SeparableClosure K →+* SeparableClosure B)
    (hi : ∀ (σ : Gal(SeparableClosure B/B)) (x : SeparableClosure K), i (r σ x) = σ (i x))
    (t : Gal(SeparableClosure B/B) →ₜ* Gal(M/K)) (f : M →+* SeparableClosure B)
    (hf : ∀ (σ : Gal(SeparableClosure B/B)) (x : M), f (t σ x) = σ (f x))
    (hg : ∀ σ, finiteGaloisRestriction M (r σ) = t σ)
    (hc : ∀ x : M, i x.val = f x) (x : relativeBr M) :
    restrictOfEmbedding r i hi (finiteInflation M x) = transportCohomology 2 t f hf x :=
  transportCohomology_comp_apply (finiteGaloisRestriction M) r t
    M.toIntermediateField.val.toRingHom i f (finiteGaloisRestriction_commutes M) hi hf hg hc x

omit [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
private theorem transport_eq_finiteTowerInflation
    {B : Type u} [Field B] [Algebra K B]
    (M : FiniteGaloisIntermediateField K (SeparableClosure K))
    (N : Type u) [Field N] [Algebra K N] [Algebra B N] [Algebra (↥M.toIntermediateField) N]
    [IsScalarTower K B N] [IsScalarTower K (↥M.toIntermediateField) N]
    [FiniteDimensional K N] [FiniteDimensional B N] [IsGalois B N]
    (i : N →ₐ[B] SeparableClosure B)
    (r : Gal(SeparableClosure B/B) →ₜ* Gal(M/K)) (f : M →+* SeparableClosure B)
    (hf : ∀ (σ : Gal(SeparableClosure B/B)) (x : M), f (r σ x) = σ (f x))
    (hg : ∀ σ : Gal(SeparableClosure B/B),
      finiteRelativeRestriction K M N (relativeBaseRestrictionHom K B N
        (embeddedGaloisRestriction (B := B) i σ)) = r σ)
    (hc : ∀ x : M, i (algebraMap (↥M.toIntermediateField) N x) = f x)
    (x : relativeBr M) :
    transportCohomology 2 r f hf x = relativeInflationOfEmbedding i
      (relativeBaseRestriction K B N (relativeInflation K M N x)) := by
  let q := finiteRelativeRestriction K M N
  let s := relativeBaseRestrictionHom K B N
  let t := embeddedGaloisRestriction (B := B) i
  let qs := q.comp s
  let k := algebraMap (↥M.toIntermediateField) N
  have hq (σ : Gal(N/K)) (a : M) : k (q σ a) = σ (k a) :=
    σ.restrictNormal_commutes (↥M.toIntermediateField) a
  have hqs (σ : Gal(N/B)) (a : M) : k (qs σ a) = σ (k a) := hq (s σ) a
  have hMid := transportCohomology_comp_apply q s qs k (RingHom.id N) k
    hq (fun _ _ => rfl) hqs (fun _ => rfl) (fun _ => rfl) x
  have hRight := transportCohomology_comp_apply qs t r
    k i.toRingHom f hqs (embeddedGaloisRestriction_commutes i) hf hg hc x
  exact hRight.symm.trans (congrArg (relativeInflationOfEmbedding i) hMid.symm)

section Compositum

variable (E : IntermediateField K (SeparableClosure K)) [FiniteDimensional K E]
    (M : FiniteGaloisIntermediateField K (SeparableClosure K))

attribute [local instance] compositumStageFiniteDimensional
attribute [local instance] leftStageAlgebra rightStageAlgebra
attribute [local instance] leftStageScalarTower rightStageScalarTower
attribute [local instance] leftStageFiniteDimensional rightStageFiniteDimensional leftStageIsGalois
attribute [local instance] leftStageValuationHasExtension rightStageValuationHasExtension

section ClosureComparison

@[reducible] local instance stageSeparableClosureAlgebra : Algebra E (SeparableClosure E) :=
  (separableClosure E (AlgebraicClosure E)).algebra

variable (j : (SeparableClosure K) ≃ₐ[E] SeparableClosure E)

/-- Restriction on the actual absolute Galois groups for a specified comparison of closures. -/
def embeddedAbsoluteRestrictionHom : Gal(SeparableClosure E/E) →ₜ* Gal((SeparableClosure K)/K) where
  toMonoidHom := (AlgEquiv.restrictScalarsHom K).comp (AlgEquiv.autCongr j.symm).toMonoidHom
  continuous_toFun := by
    let : Algebra.IsAlgebraic E (SeparableClosure K) := Algebra.IsAlgebraic.tower_top (K := K) E
    exact (GaloisCohomology.continuous_galoisRestrictScalars K E (SeparableClosure K)).comp
      (AlgebraicNumberTheory.continuous_algEquiv_autCongr j.symm)

omit [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [FiniteDimensional K E] in
theorem embeddedAbsoluteRestrictionHom_commutes
    (σ : Gal(SeparableClosure E/E)) (a : SeparableClosure K) :
    j (embeddedAbsoluteRestrictionHom K E j σ a) = σ (j a) :=
  j.apply_symm_apply (σ (j a))

/-- The actual absolute Brauer restriction for the same embedding. -/
def embeddedAbsoluteBrRestriction : Br K →+ Br E :=
  restrictOfEmbedding (embeddedAbsoluteRestrictionHom K E j) j.toRingEquiv.toRingHom
    (embeddedAbsoluteRestrictionHom_commutes K E j)

/-- The compositum mapped into the chosen separable closure of the base stage. -/
def compositumClosureEmbedding :
    (compositumStage K E M) →ₐ[E] SeparableClosure E where
  toRingHom := j.toRingEquiv.toRingHom.comp (compositumStage K E M).val.toRingHom
  commutes' := j.commutes

/-- The finite Galois image of the compositum in the chosen upper closure. -/
def compositumImage : FiniteGaloisIntermediateField E (SeparableClosure E) :=
  (compositumClosureEmbedding K E M j).finiteGaloisFieldRange

/-- The original compositum identified with its image in the upper closure. -/
def compositumImageEquiv :
    let N : IntermediateField K (SeparableClosure K) := compositumStage K E M
    let F : FiniteGaloisIntermediateField E (SeparableClosure E) := compositumImage K E M j
    let aN : Algebra (↥E) (↥N) := leftStageAlgebra K E M
    let aF : Algebra (↥E) (↥F.toIntermediateField) := F.toIntermediateField.algebra
    @AlgEquiv (↥E) (↥N) (↥F.toIntermediateField) _ _ _ _ aN.toSMul aF.toSMul := by
  intro N F aN aF
  exact (compositumClosureEmbedding K E M j).equivFieldRange

omit [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
private theorem compositumClosureEmbedding_restriction_coincides
    (σ : Gal(SeparableClosure E/E)) :
    let N : IntermediateField K (SeparableClosure K) := compositumStage K E M
    let _ : Algebra M N := rightStageAlgebra K E M
    let _ : Algebra E N := leftStageAlgebra K E M
    let _ : IsScalarTower K M N := rightStageScalarTower K E M
    let _ : IsScalarTower K E N := leftStageScalarTower K E M
    let _ : FiniteDimensional K N := compositumStageFiniteDimensional K E M
    let _ : FiniteDimensional E N := leftStageFiniteDimensional K E M
    let _ : Normal E N := (leftStageIsGalois K E M).to_normal
    finiteGaloisRestriction M (embeddedAbsoluteRestrictionHom K E j σ) =
      finiteRelativeRestriction K M N (relativeBaseRestrictionHom K E N
        (embeddedGaloisRestriction (B := ↥E) (compositumClosureEmbedding K E M j) σ)) := by
  intro N aMN aEN tKMN tKEN finKN finEN normEN
  let r := embeddedAbsoluteRestrictionHom K E j
  let s := relativeBaseRestrictionHom K E N
  let q := finiteRelativeRestriction K M N
  let i := compositumClosureEmbedding K E M j
  let t := embeddedGaloisRestriction (B := ↥E) i
  apply AlgEquiv.ext
  intro x
  apply (j.toRingEquiv.toRingHom.comp M.toIntermediateField.val.toRingHom).injective
  let fN : Gal(N/K) := s (t σ)
  have hn := fN.restrictNormal_commutes (↥M.toIntermediateField) x
  calc
    j (M.toIntermediateField.val (finiteGaloisRestriction M (r σ) x)) =
        j (r σ (M.toIntermediateField.val x)) :=
      congrArg j (finiteGaloisRestriction_commutes M (r σ) x)
    _ = σ (j (M.toIntermediateField.val x)) :=
      embeddedAbsoluteRestrictionHom_commutes K E j σ (M.toIntermediateField.val x)
    _ = j (N.val (fN (algebraMap M N x))) :=
      (embeddedGaloisRestriction_commutes i σ (algebraMap M N x)).symm
    _ = j (M.toIntermediateField.val (q fN x)) :=
      (congrArg (fun a : N => j (N.val a)) hn).symm

private def finiteStageRestrictionInClosure : Gal(SeparableClosure E / E) →ₜ* Gal(M / K) :=
  (finiteGaloisRestriction M).comp (embeddedAbsoluteRestrictionHom K E j)

private def finiteStageInClosure : M →+* SeparableClosure E :=
  j.toRingEquiv.toRingHom.comp M.toIntermediateField.val.toRingHom

omit [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [FiniteDimensional K E] in
private theorem finiteStageInClosure_commutes
    (σ : Gal(SeparableClosure E/E)) (a : M) :
    finiteStageInClosure K E M j (finiteStageRestrictionInClosure K E M j σ a) =
      σ (finiteStageInClosure K E M j a) :=
  (congrArg j (finiteGaloisRestriction_commutes M (embeddedAbsoluteRestrictionHom K E j σ) a)).trans
    (embeddedAbsoluteRestrictionHom_commutes K E j σ a.val)

omit [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [FiniteDimensional K E] in
private theorem embeddedAbsoluteBrRestriction_finiteInflation
    (N : Type u) [Field N] [Algebra K N] [Algebra E N] [Algebra (↥M.toIntermediateField) N]
    [IsScalarTower K E N] [IsScalarTower K (↥M.toIntermediateField) N]
    [FiniteDimensional K N] [FiniteDimensional E N] [IsGalois E N]
    (i : N →ₐ[E] SeparableClosure E)
    (hg : ∀ σ : Gal(SeparableClosure E/E),
      finiteGaloisRestriction M (embeddedAbsoluteRestrictionHom K E j σ) =
        finiteRelativeRestriction K M N (relativeBaseRestrictionHom K E N
          (embeddedGaloisRestriction (B := ↥E) i σ)))
    (hcoeff : ∀ x : ↥M.toIntermediateField,
      i (algebraMap (↥M.toIntermediateField) N x) = j x.val)
    (x : relativeBr M) :
    embeddedAbsoluteBrRestriction K E j (finiteInflation M x) =
      relativeInflationOfEmbedding i
        (relativeBaseRestriction K E N (relativeInflation K M N x)) := by
  let r := embeddedAbsoluteRestrictionHom K E j
  let t := finiteStageRestrictionInClosure K E M j
  let f := finiteStageInClosure K E M j
  let hf := finiteStageInClosure_commutes K E M j
  let : SMul E (SeparableClosure E) := (stageSeparableClosureAlgebra K E).toSMul
  have hStage := restrictOfEmbedding_finiteInflation_eq_transport K (B := ↥E)
    M r j.toRingEquiv.toRingHom
    (embeddedAbsoluteRestrictionHom_commutes K E j) t f hf (fun _ => rfl) (fun _ => rfl) x
  have hTower := transport_eq_finiteTowerInflation K (B := ↥E) M N i t f hf
    (fun σ => (hg σ).symm) hcoeff x
  exact hStage.trans hTower

end ClosureComparison

end Compositum

section RestrictionNormalization

attribute [local instance] compositumStageFiniteDimensional stageSeparableClosureAlgebra
attribute [local instance] leftStageAlgebra rightStageAlgebra
attribute [local instance] leftStageScalarTower rightStageScalarTower
attribute [local instance] leftStageFiniteDimensional rightStageFiniteDimensional leftStageIsGalois
attribute [local instance] leftStageValuationHasExtension rightStageValuationHasExtension

/-- Restricting an unramified stage to a finite extension amounts to inflating
through their compositum and then restricting the base. -/
theorem embeddedAbsoluteBrRestriction_unramifiedStage_compositum
    (E : IntermediateField K (SeparableClosure K)) [FiniteDimensional K E]
    (j : (SeparableClosure K) ≃ₐ[E] SeparableClosure E)
    (m : ℕ+) (x : relativeBr (unramifiedBrauerStage K m)) :
    let M := unramifiedBrauerStage K m
    let N := compositumStage K E M
    let _ : Algebra (↥M.toIntermediateField) N := rightStageAlgebra K E M
    let _ : IsScalarTower K (↥M.toIntermediateField) N := rightStageScalarTower K E M
    embeddedAbsoluteBrRestriction K E j (finiteInflation M x) =
      relativeInflationOfEmbedding (compositumClosureEmbedding K E M j)
        (relativeBaseRestriction K E N (relativeInflation K M N x)) := by
  intro M N rightAlgebra rightTower
  exact embeddedAbsoluteBrRestriction_finiteInflation K E M j (↥N)
    (compositumClosureEmbedding K E M j)
    (compositumClosureEmbedding_restriction_coincides K E M j) (fun _ => rfl) x

end RestrictionNormalization

end ClassFieldTheory.Brauer

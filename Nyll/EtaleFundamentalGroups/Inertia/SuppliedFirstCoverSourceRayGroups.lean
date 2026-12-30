/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.Group.Subgroup.Ker
public import Nyll.SchemeTheory.RingTheory.Ramification.NativeResidueAction
public import Nyll.SchemeTheory.RingTheory.Ramification.NormalizationResidueSequence

public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.RayClass.LocalRayDecomposition
public import Nyll.EtaleFundamentalGroups.Inertia.ActualNormalizationInertiaTopology
public import Nyll.EtaleFundamentalGroups.GeometricFiber.FieldSourceClosureComparison
public import Nyll.EtaleFundamentalGroups.Inertia.FirstCoverStalkDecomposition
public import Nyll.EtaleFundamentalGroups.Inertia.NormalizationActionComparison
public import Nyll.EtaleFundamentalGroups.Inertia.OpenSourceBoundaryPlaces
public import Nyll.EtaleFundamentalGroups.Inertia.StalkPlaceArtinImage
public import Nyll.EtaleFundamentalGroups.Inertia.Tame.OriginalRayLocalImages
public import Nyll.SchemeTheory.FunctionFields.GenericFieldSourceClosure
public import Nyll.SchemeTheory.FunctionFields.GenericFieldSourceStalk
public import Nyll.EtaleFundamentalGroups.GeometricFiber.FieldSourceGaloisNaturality
public import Nyll.SchemeTheory.FunctionFields.OpenImmersion

/-!
# First-cover local groups in a supplied generic field

The equality of the supplied geometric point with the canonical generic
point determines the scalar tower in the actual ambient closure. The same
stalk normalization prime then gives decomposition and inertia in the
supplied field, at its actual source place. The only transport on the
fundamental group is equality transport along that specified point equality.
-/

@[expose] public section

noncomputable section

universe u v w x

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open CategoryTheory.PreGaloisCategory AlgebraicCurve SchemeTheory
open TopologicalSpace ProCGroups.Abelian
open scoped Pointwise

namespace EtaleFundamentalGroups.Inertia

open EtaleFundamentalGroups.Tame

attribute [local instance]
  normalizationCommAlgGaloisAction
  Place.instIsPrincipalIdealRingSubtypeMemValuationSubringToValuationSubring
  Place.instIsDiscreteValuationRingSubtypeMemValuationSubringToValuationSubring
  Place.instAlgebraSubtypeMemValuationSubringToValuationSubring
  Place.instIsScalarTowerSubtypeMemValuationSubringToValuationSubring
  FunctionField.placeAmbientAlgebra
  FunctionField.placeAmbientTower

attribute [local instance] AlgebraicGeometry.isDominant_fromSpecStalk_genericPoint

attribute [local instance] AlgebraicGeometry.Scheme.Hom.isDominant_of_isOpenImmersion

private theorem suppliedStalkMap_eq
    {X U : Scheme.{u}} [IsIntegral X] [IsIntegral U]
    (j : U ⟶ X) [IsOpenImmersion j]
    {F : Type u} [Field F] (p : Spec (.of F) ⟶ U)
    [IsDominant p] [IsPreimmersion p] (a : X) :
    let : Algebra (X.presheaf.stalk a) U.functionField :=
      genericFieldSourceStalkAlgebra (U.fromSpecStalk (genericPoint U) ≫ j) a
    let : Algebra (X.presheaf.stalk a) F := genericFieldSourceStalkAlgebra (p ≫ j) a
    algebraMap (X.presheaf.stalk a) F =
      (genericFieldSourceRingEquiv p).toRingHom.comp
        (algebraMap (X.presheaf.stalk a) U.functionField) := by
  intro algAK algAF
  have hcoeff : CommRingCat.ofHom (algebraMap (X.presheaf.stalk a) F) =
      CommRingCat.ofHom (algebraMap (X.presheaf.stalk a) U.functionField) ≫
        CommRingCat.ofHom (genericFieldSourceRingEquiv p).toRingHom := by
    apply Spec.map_injective
    apply (cancel_mono (X.fromSpecStalk a)).mp
    rw [Spec.map_comp, Category.assoc,
      genericFieldSourceStalkMap_fromSpecStalk (p ≫ j) a,
      genericFieldSourceStalkMap_fromSpecStalk
        (U.fromSpecStalk (genericPoint U) ≫ j) a, ← Category.assoc]
    exact congrArg (fun f => f ≫ j) (genericFieldSourceIso_hom_fromSpecStalk p).symm
  exact congrArg CommRingCat.Hom.hom hcoeff

private theorem normalization_smul_restrictScalars
    {A : Type u} {K : Type v} {F : Type w} {Ω : Type x}
    [CommRing A] [Field K] [Field F] [Field Ω]
    [Algebra A K] [IsFractionRing A K] [Algebra A F] [IsFractionRing A F]
    [Algebra K F] [Algebra K Ω] [Algebra F Ω] [IsScalarTower K F Ω]
    [Algebra A Ω] [IsScalarTower A K Ω] [IsScalarTower A F Ω]
    [Algebra.IsAlgebraic K Ω] [Algebra.IsAlgebraic F Ω]
    (σ : Gal(Ω/F)) (b : normalizationCommAlgCat A Ω) :
    (σ.restrictScalars K) • b = σ • b := by
  apply Subtype.ext
  have hK := congrArg (fun f : normalizationCommAlgCat A Ω →+* Ω => f b)
    (normalizationCommAlg_action_comp_inclusion A K Ω (σ.restrictScalars K))
  have hF := congrArg (fun f : normalizationCommAlgCat A Ω →+* Ω => f b)
    (normalizationCommAlg_action_comp_inclusion A F Ω σ)
  exact hK.symm.trans hF

/-- The decomposition and inertia images agree when both groups pull back
along the same surjective restriction and the quotient maps commute. -/
private theorem subgroup_images_of_surjective_restriction
    {G : Type u} {H : Type v} {P : Type w} {M : Type x}
    [Group G] [Group H] [Group P] [Group M]
    (r : H →* G) (hr : Function.Surjective r) (f : G →* P) (h : H →* M) (q : M →* P)
    (hfg : ∀ x, q (h x) = f (r x))
    {D I : Subgroup G} {E J : Subgroup H}
    (hDE : D.comap r = E) (hIJ : I.comap r = J) :
    (f.comp D.subtype).range = (h.comp E.subtype).range.map q ∧
      I.map f = (h.comp J.subtype).range.map q := by
  have hcomp : f.comp r = q.comp h := MonoidHom.ext (fun x => (hfg x).symm)
  have image (S : Subgroup G) (T : Subgroup H) (hst : S.comap r = T) :
      S.map f = (h.comp T.subtype).range.map q := by
    rw [MonoidHom.range_comp, Subgroup.range_subtype, Subgroup.map_map, ← hcomp,
      ← hst, ← Subgroup.map_map, Subgroup.map_comap_eq_self_of_surjective hr]
  rw [MonoidHom.range_comp, Subgroup.range_subtype]
  exact ⟨image D E hDE, image I J hIJ⟩

private theorem normalization_groups_restrictScalars
    {A : Type u} {K : Type v} {F : Type w} {Ω : Type x}
    [CommRing A] [Field K] [Field F] [Field Ω]
    [Algebra A K] [IsFractionRing A K] [Algebra A F] [IsFractionRing A F]
    [Algebra K F] [Algebra K Ω] [Algebra F Ω] [IsScalarTower K F Ω]
    [Algebra A Ω] [IsScalarTower A K Ω] [IsScalarTower A F Ω]
    [Algebra.IsAlgebraic K Ω] [Algebra.IsAlgebraic F Ω]
    (Qs : Ideal (normalizationCommAlgCat A Ω)) :
    (MulAction.stabilizer Gal(Ω/K) Qs).comap
      (AlgEquiv.restrictScalarsHom K) = MulAction.stabilizer Gal(Ω/F) Qs ∧
    (Qs.inertia Gal(Ω/K)).comap (AlgEquiv.restrictScalarsHom K) =
      Qs.inertia Gal(Ω/F) := by
  have hDscalar : (MulAction.stabilizer Gal(Ω/K) Qs).comap
      (AlgEquiv.restrictScalarsHom K) = MulAction.stabilizer Gal(Ω/F) Qs := by
    apply Subgroup.ext
    intro σ
    change ((σ.restrictScalars K) • Qs = Qs) ↔ (σ • Qs = Qs)
    have heq : (σ.restrictScalars K) • Qs = σ • Qs := by
      apply Ideal.ext
      intro b
      rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem,
        Ideal.mem_pointwise_smul_iff_inv_smul_mem]
      change (σ⁻¹).restrictScalars K • b ∈ Qs ↔ σ⁻¹ • b ∈ Qs
      rw [normalization_smul_restrictScalars]
    exact Iff.of_eq (congrArg (fun I : Ideal (normalizationCommAlgCat A Ω) => I = Qs) heq)
  have hIscalar : (Qs.inertia Gal(Ω/K)).comap (AlgEquiv.restrictScalarsHom K) =
      Qs.inertia Gal(Ω/F) := by
    apply Subgroup.ext
    intro σ
    have haction (b : normalizationCommAlgCat A Ω) :
        (σ.restrictScalars K) • b = σ • b :=
      normalization_smul_restrictScalars
        (A := A) («K» := K) (F := F) («Ω» := Ω) σ b
    constructor
    · intro hσ b
      exact Eq.mp (congrArg (fun z : normalizationCommAlgCat A Ω => z - b ∈ Qs)
        (haction b)) (hσ b)
    · intro hσ b
      exact Eq.mpr (congrArg (fun z : normalizationCommAlgCat A Ω => z - b ∈ Qs)
        (haction b)) (hσ b)
  exact ⟨hDscalar, hIscalar⟩

variable (k κ : Type u) [Field k] [Finite k] [Field κ]
  [Algebra k κ] [IsAlgClosed κ] [IsSepClosure k κ]
  {X U : Scheme.{u}} [IsIntegral X] [IsIntegral U] [IsNormalIntegral U]
  (c : X ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 c] [IsProper c]
  (j : U ⟶ X) [IsOpenImmersion j]
  {F : Type u} [Field F] [Algebra k F]
  (p : Spec (.of F) ⟶ U) [IsDominant p] [IsPreimmersion p]
  (hp : p ≫ (j ≫ c) = Spec.map (CommRingCat.ofHom (algebraMap k F)))
  [Algebra U.functionField (SeparableClosure F)]
  [IsSepClosure U.functionField (SeparableClosure F)]

local notation "K" => U.functionField
local notation "Ω" => SeparableClosure F
local notation "p₀" => U.fromSpecStalk (genericPoint U)
local notation "π" => arithmeticFundamentalGroupHom k κ (j ≫ c) (U.genericExtensionMorphism Ω)

/-- A closed point of the original canonical first cover supplies both
native local groups at the actual supplied-source place. Equality transport
of the geometric point is retained in the map to the same first quotient. -/
theorem firstCoverNormalizationPoint_exists_suppliedPlaceSourceGroups
    (hpoint : ξ F Ω ≫ p = U.genericExtensionMorphism Ω)
    (x : FirstCoverNormalizationPoint j Ω π)
    (hclosed : IsClosed ({firstCoverNormalizationBase j Ω π x} : Set X)) :
    let v := genericSourcePlaceEquiv c j p hp
      ⟨firstCoverNormalizationBase j Ω π x, mem_closedPoints_iff.mpr hclosed⟩
    let q := (arithmeticFirstMk (π).toMonoidHom.ker).toMonoidHom.comp
      (continuousConjAut (eqToIso (congrArg fiber hpoint))).toMonoidHom
    ∃ Q : Ideal (normalizationCommAlgCat v.toValuationSubring Ω), Q.IsMaximal ∧
      MulAction.stabilizer (ArithmeticFirstQuotient (π).toMonoidHom.ker) x =
        (placeFieldSourceDecompositionHom p v Q).range.map q ∧
      MulAction.stabilizer (ArithmeticFirstQuotient (π).toMonoidHom.ker) x ⊓
          (arithmeticFirstProjection π).toMonoidHom.ker =
        (placeFieldSourceInertiaHom p v Q).toMonoidHom.range.map q := by
  obtain ⟨z, rfl⟩ : ∃ z : (U.genericExtensionMorphism Ω ≫ j).normalization,
      firstCoverNormalizationPointMk j Ω π z = x := Quotient.exists_rep x
  intro v q
  change IsClosed ({(U.genericExtensionMorphism Ω ≫ j).fromNormalization z} : Set X) at hclosed
  let a := (U.genericExtensionMorphism Ω ≫ j).fromNormalization z
  let A := X.presheaf.stalk a
  let : Algebra K F := genericFieldSourceFunctionFieldAlgebra p
  have : IsScalarTower K F Ω := genericFieldSourceClosure_isScalarTower_of_point p hpoint
  let : Algebra A K := genericFieldSourceStalkAlgebra (p₀ ≫ j) a
  have : IsFractionRing A K := genericFieldSourceStalk_isFractionRing (p₀ ≫ j) a
  let : Algebra A Ω := ((algebraMap K Ω).comp (algebraMap A K)).toAlgebra
  have : IsScalarTower A K Ω := IsScalarTower.of_algebraMap_eq' rfl
  let : Algebra A F :=
    ((genericFieldSourceRingEquiv p).toRingHom.comp (algebraMap A K)).toAlgebra
  have : IsFractionRing A F := IsFractionRing.of_algEquiv
    (AlgEquiv.ofCommutes (e := genericFieldSourceRingEquiv p) (fun _ => rfl))
  have : IsScalarTower A F Ω := by
    apply IsScalarTower.of_algebraMap_eq'
    apply RingHom.ext
    intro b
    exact IsScalarTower.algebraMap_apply K F Ω (algebraMap A K b)
  let s := AlgEquiv.extendScalarsHomOfSurjective
    (R := K) (S := F) (A := Ω) (genericFieldSourceRingEquiv p).surjective
  have hs (σ : Gal(Ω/K)) : (s σ).restrictScalars K = σ := by
    apply AlgEquiv.ext
    intro b
    rfl
  let T := continuousConjAut (eqToIso (congrArg fiber hpoint))
  have hmap (σ : Gal(Ω/F)) :
      T (fieldSourceAbsoluteGaloisHom F Ω p σ) =
        fieldSourceAbsoluteGaloisHom K Ω p₀ (σ.restrictScalars K) :=
    fieldSourceAbsoluteGaloisHom_eqToIso K F Ω p p₀ hpoint σ
  have hmapq (σ : Gal(Ω/F)) :
      q (fieldSourceAbsoluteGaloisHom F Ω p σ) =
        arithmeticFirstMk (π).toMonoidHom.ker
          (fieldSourceAbsoluteGaloisHom K Ω p₀ (σ.restrictScalars K)) :=
    congrArg (arithmeticFirstMk (π).toMonoidHom.ker) (hmap σ)
  have hlocal := firstCoverNormalizationPoint_exists_stalkPrime_decomposition_inertia
    k κ Ω c (𝟙 X) j
  obtain ⟨Qs, hQs, hDsRaw, hIsRaw⟩ := hlocal z a rfl hclosed
  have hDs :
      MulAction.stabilizer (ArithmeticFirstQuotient (π).toMonoidHom.ker)
          (firstCoverNormalizationPointMk j Ω π z) =
        (((arithmeticFirstMk (π).toMonoidHom.ker).toMonoidHom.comp
          (fieldSourceAbsoluteGaloisHom K Ω p₀).toMonoidHom).comp
          (normalizationDecompositionInclusion A K Ω Qs)).range := hDsRaw
  have hIs :
      MulAction.stabilizer (ArithmeticFirstQuotient (π).toMonoidHom.ker)
          (firstCoverNormalizationPointMk j Ω π z) ⊓
          (arithmeticFirstProjection π).toMonoidHom.ker =
        (Qs.inertia Gal(Ω/K)).map
          ((arithmeticFirstMk (π).toMonoidHom.ker).toMonoidHom.comp
            (fieldSourceAbsoluteGaloisHom K Ω p₀).toMonoidHom) := hIsRaw
  have hv : (algebraMap A F).range = v.toValuationSubring.toSubring := by
    change ((genericFieldSourceRingEquiv p).toRingHom.comp (algebraMap A K)).range = _
    rw [← suppliedStalkMap_eq j p a]
    exact closedPointSourcePlace_range c (p ≫ j) ((Category.assoc p j c).trans hp)
      ⟨a, mem_closedPoints_iff.mpr hclosed⟩
  have hplacePrime :=
    exists_placeNormalizationPrime_decomposition_inertia_eq_of_range
      (k := k) («K» := F) A Ω v hv
  obtain ⟨Qraw, hQraw, hDraw, hIraw⟩ := @hplacePrime Qs hQs
  let Q : Ideal (normalizationCommAlgCat v.toValuationSubring Ω) := Qraw
  have hQ : Q.IsMaximal := hQraw
  have hDplace : MulAction.stabilizer Gal(Ω/F) Qs = MulAction.stabilizer Gal(Ω/F) Q :=
    (normalizationCommAlg_stabilizer_eq_fractionFieldStabilizer
      (A := A) («F» := F) («Ω» := Ω) Qs).trans
      (hDraw.trans
        (normalizationCommAlg_stabilizer_eq_fractionFieldStabilizer
          (A := v.toValuationSubring) («F» := F) («Ω» := Ω) Q).symm)
  have hIplace : Qs.inertia Gal(Ω/F) = Q.inertia Gal(Ω/F) :=
    (normalizationCommAlg_inertia_eq_fractionFieldInertia
      (A := A) («F» := F) («Ω» := Ω) Qs).trans
      (hIraw.trans
        (normalizationCommAlg_inertia_eq_fractionFieldInertia
          (A := v.toValuationSubring) («F» := F) («Ω» := Ω) Q).symm)
  obtain ⟨hDscalar, hIscalar⟩ := normalization_groups_restrictScalars
    (A := A) («K» := K) (F := F) («Ω» := Ω) Qs
  let f := (arithmeticFirstMk (π).toMonoidHom.ker).toMonoidHom.comp
    (fieldSourceAbsoluteGaloisHom K Ω p₀).toMonoidHom
  let h := (fieldSourceAbsoluteGaloisHom F Ω p).toMonoidHom
  have hsurj : Function.Surjective
      (AlgEquiv.restrictScalarsHom K : Gal(Ω/F) →* Gal(Ω/K)) :=
    fun σ => ⟨s σ, hs σ⟩
  have himages := subgroup_images_of_surjective_restriction
    (AlgEquiv.restrictScalarsHom K) hsurj f h q hmapq
    (hDscalar.trans hDplace) (hIscalar.trans hIplace)
  exact ⟨Q, hQ, hDs.trans himages.1, hIs.trans himages.2⟩

end EtaleFundamentalGroups.Inertia

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.PointSections.FirstCoverSectionFamilies
public import Nyll.AnabelianGeometry.FiniteField.PointSections.InteriorSectionCriterion
public import Nyll.EtaleFundamentalGroups.FiniteEtale.FiniteField.CoefficientPullback
public import Mathlib.AlgebraicGeometry.OpenImmersion

/-!
# Interior incidence through the original finite constant cover

The actual constant-cover open is the full inverse image of the original
open. The common-source normalization isomorphism therefore preserves both
closedness and interior incidence of its original first-cover points. With
the already-proved point-specific section comparison, this identifies
interior sections over an open arithmetic domain with full interior sections
of the actual finite constant cover.
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open CategoryTheory.PreGaloisCategory EtaleFundamentalGroups EtaleFundamentalGroups.Inertia
open ProCGroups.Abelian

namespace AlgebraicGeometry.FiniteEtale

/-- The original constant-base-change open is exactly the inverse image
of the original open subset. -/
theorem range_constantBaseChangeOpen
    (k E : Type u) [Field k] [Field E] [Algebra k E]
    [IsFiniteEtale (Spec.map (CommRingCat.ofHom (algebraMap k E)))]
    {X U : Scheme.{u}} (c : X ⟶ Spec (.of k)) (j : U ⟶ X) [IsOpenImmersion j] :
    Set.range (constantBaseChangeOpen k E c j) =
      ((pullback c).obj (originalConstantFieldCover k E)).hom ⁻¹' Set.range j := by
  let b := ((pullback c).obj (originalConstantFieldCover k E)).hom
  let h := coefficientBaseChange_isPullback (originalConstantFieldCover k E).hom c j
  calc
    Set.range (constantBaseChangeOpen k E c j) = Set.range (Limits.pullback.fst b j) := by
      have hmap := congrArg
        (fun q : Limits.pullback (originalConstantFieldCover k E).hom (j ≫ c) ⟶
            Limits.pullback (originalConstantFieldCover k E).hom c =>
          Set.range q) h.isoPullback_hom_fst
      have hsurj : Function.Surjective h.isoPullback.hom := fun z =>
        ⟨h.isoPullback.inv z, Scheme.inv_hom_apply h.isoPullback z⟩
      exact hmap.symm.trans (hsurj.range_comp (Limits.pullback.fst b j))
    _ = b ⁻¹' Set.range j := IsOpenImmersion.range_pullbackFst j b

end AlgebraicGeometry.FiniteEtale

namespace AnabelianGeometry.FiniteField.ArithmeticSection

private local instance connectedLeftIntegral
    {U : Scheme.{u}} [IsIntegral U] [IsNormalIntegral U]
    (W : FiniteEtale U) [IsConnected W] : IsIntegral W.left :=
  isIntegral_left_of_isConnected_finiteEtale W

variable (k κ Ω : Type u) [Field k] [Finite k] [Field κ] [Field Ω]
  [Algebra k κ] [IsSepClosure k κ] [IsSepClosed κ]
  {X U : Scheme.{u}} [IsIntegral X] [IsNormalIntegral X]
  [IsIntegral U] [IsNormalIntegral U] [IsLocallyNoetherian U]
  [Algebra U.functionField Ω] [IsSepClosure U.functionField Ω] [IsSepClosed Ω]
  (c : X ⟶ Spec (.of k)) [GeometricallyConnected c]
  (j : U ⟶ X) [IsOpenImmersion j] [GeometricallyConnected (j ≫ c)]
  (E : IntermediateField k κ) [IsSepClosure E κ]
  [IsFiniteEtale (Spec.map (CommRingCat.ofHom (algebraMap k E)))]
  (G : OpenSubgroup Gal(κ/k)) (hfix : E.fixingSubgroup = G.toSubgroup)
  (a : G ≃ₜ* Gal(κ/E))
  (ha : ∀ (σ : G) (x : κ), a σ x = (σ : Gal(κ/k)) x)

local notation "π" => arithmeticFundamentalGroupHom k κ (j ≫ c) (U.genericExtensionMorphism Ω)
local notation "W" => CategoryTheory.Functor.obj (pullback (j ≫ c))
  (originalConstantFieldCover k E)
local notation "fE" => Limits.pullback.fst
  (Spec.map (CommRingCat.ofHom (algebraMap k E))) (j ≫ c)
local notation "jE" => constantBaseChangeOpen k E c j

omit [IsIntegral X] [IsNormalIntegral X] [GeometricallyConnected c] in
/-- The same absolute-normalization representatives separately preserve
closedness of the center and membership in the original open curve. -/
theorem constantCoverFirstNormalizationPointEquiv_closed_and_interior_comparison
    (x : FirstCoverNormalizationPoint j Ω π) :
    let : Algebra U.functionField (W).left.functionField := finiteEtaleFunctionFieldAlgebra W
    let := constantCoverGenericFieldAlgebra k κ Ω (j ≫ c) E
    let := constantCover_genericField_isScalarTower k κ Ω (j ≫ c) E
    let := constantCover_isSepClosure k κ Ω (j ≫ c) E
    let πE := arithmeticFundamentalGroupHom E κ fE ((W).left.genericExtensionMorphism Ω)
    let xE := constantCoverFirstNormalizationPointEquiv k κ Ω c j E G hfix a ha x
    (IsClosed ({firstCoverNormalizationBase j Ω π x} : Set X) ↔
      IsClosed ({firstCoverNormalizationBase jE Ω πE xE} :
        Set (constantBaseChangeCompactification k E c))) ∧
    (firstCoverNormalizationBase j Ω π x ∈ Set.range j ↔
      firstCoverNormalizationBase jE Ω πE xE ∈ Set.range jE) := by
  intro instFL instLΩ towerFLΩ instSep πE xE
  obtain ⟨z, hz⟩ : ∃ z, firstCoverNormalizationPointMk j Ω π z = x := Quotient.exists_rep x
  subst x
  let f := U.genericExtensionMorphism Ω ≫ j
  let p := (W).left.genericExtensionMorphism Ω ≫ jE
  let b := ((pullback c).obj (originalConstantFieldCover k E)).hom
  have hfactor : p ≫ b = f := by
    change ((W).left.genericExtensionMorphism Ω ≫ jE) ≫ b = _
    rw [Category.assoc, constantBaseChangeOpen_original, ← Category.assoc,
      constantCover_genericPoint_comp]
  let eN := finiteTargetNormalizationIso f p b hfactor
  have hclosed := finiteTargetNormalizationIso_closed_base_iff f p b hfactor z
  have hbase : b (p.fromNormalization (eN.hom z)) = f.fromNormalization z :=
    congrArg (fun m => m z) (finiteTargetNormalizationIso_hom_fromNormalization f p b hfactor)
  have hopen : f.fromNormalization z ∈ Set.range j ↔
      p.fromNormalization (eN.hom z) ∈ Set.range jE := by
    rw [range_constantBaseChangeOpen]
    change f.fromNormalization z ∈ Set.range j ↔
      b (p.fromNormalization (eN.hom z)) ∈ Set.range j
    rw [hbase]
  have hleft := firstCoverNormalizationBase_mk j Ω π z
  have hpoint := constantCoverFirstNormalizationPointEquiv_mk k κ Ω c j E G hfix a ha z
  have hright : firstCoverNormalizationBase jE Ω πE xE =
      p.fromNormalization (eN.hom z) :=
    (congrArg (firstCoverNormalizationBase jE Ω πE) hpoint).trans
      (firstCoverNormalizationBase_mk jE Ω πE _)
  exact (congrArg₂ (fun u v =>
    (IsClosed ({u} : Set X) ↔ IsClosed ({v} : Set (constantBaseChangeCompactification k E c))) ∧
      (u ∈ Set.range j ↔ v ∈ Set.range jE)) hleft hright).mpr ⟨hclosed, hopen⟩

omit [IsIntegral X] [IsNormalIntegral X] [GeometricallyConnected c] in
/-- The actual first-cover point equivalence preserves closed centers. -/
theorem constantCoverFirstNormalizationPointEquiv_closed_iff
    (x : FirstCoverNormalizationPoint j Ω π) :
    let : Algebra U.functionField (W).left.functionField := finiteEtaleFunctionFieldAlgebra W
    let := constantCoverGenericFieldAlgebra k κ Ω (j ≫ c) E
    let := constantCover_genericField_isScalarTower k κ Ω (j ≫ c) E
    let := constantCover_isSepClosure k κ Ω (j ≫ c) E
    let πE := arithmeticFundamentalGroupHom E κ fE ((W).left.genericExtensionMorphism Ω)
    let xE := constantCoverFirstNormalizationPointEquiv k κ Ω c j E G hfix a ha x
    IsClosed ({firstCoverNormalizationBase j Ω π x} : Set X) ↔
      IsClosed ({firstCoverNormalizationBase jE Ω πE xE} :
        Set (constantBaseChangeCompactification k E c)) := by
  intro instFL instLΩ towerFLΩ instSep πE xE
  exact (constantCoverFirstNormalizationPointEquiv_closed_and_interior_comparison
    k κ Ω c j E G hfix a ha x).1

omit [IsIntegral X] [IsNormalIntegral X] [GeometricallyConnected c] in
/-- The actual first-cover point equivalence preserves membership in the
open curve, and hence also its original boundary. -/
theorem constantCoverFirstNormalizationPointEquiv_interior_iff
    (x : FirstCoverNormalizationPoint j Ω π) :
    let : Algebra U.functionField (W).left.functionField := finiteEtaleFunctionFieldAlgebra W
    let := constantCoverGenericFieldAlgebra k κ Ω (j ≫ c) E
    let := constantCover_genericField_isScalarTower k κ Ω (j ≫ c) E
    let := constantCover_isSepClosure k κ Ω (j ≫ c) E
    let πE := arithmeticFundamentalGroupHom E κ fE ((W).left.genericExtensionMorphism Ω)
    let xE := constantCoverFirstNormalizationPointEquiv k κ Ω c j E G hfix a ha x
    firstCoverNormalizationBase j Ω π x ∈ Set.range j ↔
      firstCoverNormalizationBase jE Ω πE xE ∈ Set.range jE := by
  intro instFL instLΩ towerFLΩ instSep πE xE
  exact (constantCoverFirstNormalizationPointEquiv_closed_and_interior_comparison
    k κ Ω c j E G hfix a ha x).2

omit [IsIntegral X] [IsNormalIntegral X] [GeometricallyConnected c] in
/-- The actual first-cover point equivalence preserves closed interior
points through the same absolute-normalization representatives. -/
theorem constantCoverFirstNormalizationPointEquiv_closed_interior_iff
    (x : FirstCoverNormalizationPoint j Ω π) :
    let : Algebra U.functionField (W).left.functionField := finiteEtaleFunctionFieldAlgebra W
    let := constantCoverGenericFieldAlgebra k κ Ω (j ≫ c) E
    let := constantCover_genericField_isScalarTower k κ Ω (j ≫ c) E
    let := constantCover_isSepClosure k κ Ω (j ≫ c) E
    let πE := arithmeticFundamentalGroupHom E κ fE ((W).left.genericExtensionMorphism Ω)
    let xE := constantCoverFirstNormalizationPointEquiv k κ Ω c j E G hfix a ha x
    (IsClosed ({firstCoverNormalizationBase j Ω π x} : Set X) ∧
      firstCoverNormalizationBase j Ω π x ∈ Set.range j) ↔
    (IsClosed ({firstCoverNormalizationBase jE Ω πE xE} :
        Set (constantBaseChangeCompactification k E c)) ∧
      firstCoverNormalizationBase jE Ω πE xE ∈ Set.range jE) := by
  intro instFL instLΩ towerFLΩ instSep πE xE
  obtain ⟨hclosed, hopen⟩ :=
    constantCoverFirstNormalizationPointEquiv_closed_and_interior_comparison
      k κ Ω c j E G hfix a ha x
  exact and_congr hclosed hopen

/-- An original open-domain section belongs to an interior point precisely
when its canonical full section on the actual constant cover does. -/
theorem isInteriorGeometric_iff_canonicalConstantCover
    (s : ArithmeticSection (arithmeticFirstProjection π) G) :
    let : Algebra U.functionField (W).left.functionField := finiteEtaleFunctionFieldAlgebra W
    let := constantCoverGenericFieldAlgebra k κ Ω (j ≫ c) E
    let := constantCover_genericField_isScalarTower k κ Ω (j ≫ c) E
    let := constantCover_isSepClosure k κ Ω (j ≫ c) E
    let πE := arithmeticFundamentalGroupHom E κ fE ((W).left.genericExtensionMorphism Ω)
    s.IsInteriorGeometric j Ω (arithmeticFirstMk (π).toMonoidHom.ker) ↔
      (constantCoverGenericSection k κ Ω c j E G hfix a ha s).IsInteriorGeometric
        jE Ω (arithmeticFirstMk πE.toMonoidHom.ker) := by
  intro instFL instLΩ towerFLΩ instSep πE
  let sE := constantCoverGenericSection k κ Ω c j E G hfix a ha s
  let eX := constantCoverFirstNormalizationPointEquiv k κ Ω c j E G hfix a ha
  refine (s.isInteriorGeometric_iff_exists_firstCoverNormalizationPoint j Ω π).trans ?_
  refine Iff.trans ?_
    (sE.isInteriorGeometric_iff_exists_firstCoverNormalizationPoint jE Ω πE).symm
  constructor
  · rintro ⟨x, hclosed, hopen, hs⟩
    have hx := (constantCoverFirstNormalizationPointEquiv_closed_interior_iff
      k κ Ω c j E G hfix a ha x).mp ⟨hclosed, hopen⟩
    exact ⟨eX x, hx.1, hx.2,
      (constantCoverGenericSection_range_le_stabilizer_iff
        k κ Ω c j E G hfix a ha s x).mpr hs⟩
  · rintro ⟨y, hclosed, hopen, hs⟩
    obtain ⟨x, rfl⟩ := eX.surjective y
    have hx := (constantCoverFirstNormalizationPointEquiv_closed_interior_iff
      k κ Ω c j E G hfix a ha x).mpr ⟨hclosed, hopen⟩
    exact ⟨x, hx.1, hx.2,
      (constantCoverGenericSection_range_le_stabilizer_iff
        k κ Ω c j E G hfix a ha s x).mp hs⟩

end AnabelianGeometry.FiniteField.ArithmeticSection

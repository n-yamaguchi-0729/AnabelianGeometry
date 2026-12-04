/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Geometry.Curves.GeometricGenus
public import Nyll.AlgebraicCurves.Models.Construction.GenericSourceFieldPresentation
public import Nyll.AnabelianGeometry.FiniteField.ConstantCovers.ConstantCoverFieldRange
public import Nyll.AnabelianGeometry.FiniteField.ConstantCovers.ConstantStageFieldPresentation
public import Nyll.AnabelianGeometry.FiniteField.GenusZeroConstantModel
public import Nyll.AnabelianGeometry.FiniteField.PointSections.MarkedBasePointReconstruction
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.Artin.GeometricArtinBoundaryStages
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.Artin.GeometricArtinKernel
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.Fields.FiniteConstantsInClosure
public import Nyll.EtaleFundamentalGroups.GeometricFiber.FieldIsomorphismSource
public import Nyll.ProCGroups.Abelian.ArithmeticFirstQuotient
public import Nyll.ProCGroups.Abelian.IntrinsicFirstQuotient
public import Nyll.ProCGroups.Abelian.SigmaMixedQuotient
public import Nyll.SchemeTheory.FunctionFields.GeometricIntegrality
public import Nyll.SchemeTheory.FunctionFields.StructureMorphism
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.Fields.ConstantExtensionGalois

public import Nyll.AnabelianGeometry.GrothendieckConjecture.MStep.FiniteField.MixedQuotient.AffineCurves.AffineSchemeReconstruction
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.ConstantStageTailAbelianComparison
public import Nyll.AnabelianGeometry.FiniteField.RayClass.ConstantStageRayConstruction
public import Nyll.AnabelianGeometry.FiniteField.ConstantCovers.ConstantStageAbelianDetection
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.MarkedSchemeAbelianComparison
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.Fields.GeometricClosureIsomorphism
public import Nyll.EtaleFundamentalGroups.GeometricFiber.ArithmeticSurjective
public import Nyll.ProCGroups.Topologies.ContinuousMonoidHom
public import Nyll.SchemeTheory.Morphisms.GeometricallyIrreducibleConnected

/-!
# Semilinear curve reconstruction and the induced arithmetic first quotient

For affine hyperbolic curves over a finite field with at least three
geometric boundary points, a marked mixed arithmetic isomorphism `e`
preserving the arithmetic projection yields a semilinear isomorphism of
the curves. The boundary need not split over the base field.
Genus zero with three or four geometric boundary points is included.

## Mathematical statement

Write `Πᵢ = π₁ᵉᵗ(Uᵢ, ξᵢ)`, `ρᵢ : Πᵢ → G_k`, and `Δᵢ = ker ρᵢ`.
All commutators below are closed. For the prime set `Σ = sigma`, set
`NΣ(Δᵢ) = ker(Δᵢ′ → (Δᵢ′ / Δᵢ″)^Σ)`, viewed as a subgroup of `Πᵢ`,
and `Πᵢᵐⁱˣ = Πᵢ / NΣ(Δᵢ)`. The first quotient is
`Πᵢ⁽¹⁾ = Πᵢ / Δᵢ′`; its geometric kernel is `Aᵢ = Δᵢ / Δᵢ′`.
Thus the full geometric abelianization is retained, including its wild part.

Let `gᵢ` be the genus of `Xᵢ` and `rᵢ` the number of geometric boundary
points. Assume `2gᵢ - 2 + rᵢ > 0`, `r₁ ≥ 3`, and that `Σ` contains a
prime different from `char(k)`. Every continuous group isomorphism
`e : Π₁ᵐⁱˣ ≃ Π₂ᵐⁱˣ` over `G_k` induces `e₁ : Π₁⁽¹⁾ ≃ Π₂⁽¹⁾`.
There exist a constant-field automorphism `σ`, a semilinear curve
isomorphism `f : U₁ ≅ U₂` extending to the compactifications, and a
compatible lift of geometric generic points, such that the induced map
`f₁ : Π₁⁽¹⁾ ≃ Π₂⁽¹⁾` satisfies

* `f₁(a) = e₁(a)` for every `a ∈ A₁`;
* `f₁(z) = b⁻¹ e₁(z) b` for every `z ∈ Π₁⁽¹⁾`, for one `b ∈ A₂`.

The theorem below also retains the function-field and closed-point maps
constructed from `e`, together with their compatibility squares.
Neither uniqueness nor realization on the entire mixed quotient is asserted.

`finiteField_mixed_reconstruction` retains the function-field isomorphism,
the automorphism of the finite constant field, the compactification and
open-curve isomorphisms, the generic-source square, and an extension to
the separable closures. Its group-theoretic conclusion compares the
induced first map with the first map of `e`: they agree on the geometric
kernel, and one geometric inner conjugation relates them on the entire
arithmetic first quotient. Both maps are defined in the statement.

The field and scheme maps come from `FiniteFieldSchemeReconstruction`.
The same extension to the separable closures supplies the full abelian
comparison on the original curve and on every sufficiently large constant
stage. Cofinal detection gives the stated first-quotient comparison.

This is the finite-field mixed stage of the GCFT reconstruction route;
see [Yamaguchi (2024), §2](https://arxiv.org/abs/2302.09253) and
[Tamagawa (1997), §4](https://doi.org/10.1023/A:1000114400142).
Its first-quotient conclusion has the form of `lem:realization-descent`
and `thm:elementary-affine-finite` in Yamaguchi, *Metabelian geometry over
hyperbolic curves*, v86. That manuscript uses tame fundamental groups;
the input here is a mixed quotient of the full étale groups. This theorem
covers the subcase with at least three geometric boundary points. The
manuscript's elementary affine result also treats two boundary points,
using a separate additivity argument.

Realizing the induced arithmetic first quotient is the finite-field
conclusion of that manuscript. Realizing the entire mixed isomorphism
and a full strong Isom theorem are stronger independent targets.
The point-count input uses the proper-curve Lefschetz formula through
`EtaleCohomology.FiniteFieldCurve.smoothProperCurve_lefschetz`;
affine boundary contributions are treated through inertia.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open AlgebraicGeometry.SmoothProperCurve AlgebraicCurve TopologicalSpace
open FunctionField FunctionField.RayClass LocalClassFieldTheory
open EtaleFundamentalGroups EtaleFundamentalGroups.Inertia EtaleFundamentalGroups.Tame
open ProCGroups.Abelian ProCGroups.Abelian.MixedAbelianProSigma

namespace AnabelianGeometry.FiniteField

open ArithmeticSection

attribute [local instance] AlgebraicGeometry.FiniteEtale.genericPoint_isDominant

attribute [local instance]
  stageRatFuncAlgebra stageRatFuncTower stageFunctionField stagePrincipalDivisors
  FunctionField.constantAlgebra FunctionField.constantScalarTower
  constantStageRayReconstruction_firstOpenGeometricallyIntegral
  GeometricallyIrreducible.geometricallyConnected

private local instance geometricallyIntegralConnected
    {K : Type} [Field K] {X : Scheme}
    (f : X ⟶ Spec (.of K)) [GeometricallyIntegral f] : GeometricallyConnected f := by
  constructor
  intro L instL v Z fst snd h
  have : IsIntegral Z := GeometricallyIntegral.geometrically_isIntegral v fst snd h
  infer_instance

private local instance smoothOpenCurve
    {k : Type} [Field k] {X U : Scheme}
    (c : X ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 c]
    (j : U ⟶ X) [IsOpenImmersion j] : SmoothOfRelativeDimension 1 (j ≫ c) :=
  inferInstanceAs (SmoothOfRelativeDimension (0 + 1) (j ≫ c))

variable (k κ : Type) [Field k] [Finite k] [Field κ]
  [Algebra k κ] [IsSepClosure k κ] [IsSepClosed κ] [IsAlgClosed κ]
  {X₁ X₂ U₁ U₂ : Scheme}
  [IsIntegral X₁] [IsNormalIntegral X₁] [IsIntegral X₂] [IsNormalIntegral X₂]
  [IsAffine U₁] [IsIntegral U₁] [IsNormalIntegral U₁]
  [IsAffine U₂] [IsIntegral U₂] [IsNormalIntegral U₂]
  (c₁ : X₁ ⟶ Spec (.of k)) (c₂ : X₂ ⟶ Spec (.of k))
  [IsProper c₁] [SmoothOfRelativeDimension 1 c₁] [GeometricallyIntegral c₁]
  [IsProper c₂] [SmoothOfRelativeDimension 1 c₂] [GeometricallyIntegral c₂]
  (j₁ : U₁ ⟶ X₁) (j₂ : U₂ ⟶ X₂)
  [IsOpenImmersion j₁] [IsOpenImmersion j₂]

local notation "Ω₁" => SeparableClosure U₁.functionField
local notation "Ω₂" => SeparableClosure U₂.functionField

private local instance firstOpenGeometricallyIntegral : GeometricallyIntegral (j₁ ≫ c₁) := by
  have : Surjective (j₁ ≫ c₁) :=
    ⟨fun y => ⟨Nonempty.some inferInstance, Subsingleton.elim _ y⟩⟩
  exact GeometricallyIntegral.comp_of_isOpenImmersion j₁ c₁
private local instance secondOpenGeometricallyIntegral : GeometricallyIntegral (j₂ ≫ c₂) := by
  have : Surjective (j₂ ≫ c₂) :=
    ⟨fun y => ⟨Nonempty.some inferInstance, Subsingleton.elim _ y⟩⟩
  exact GeometricallyIntegral.comp_of_isOpenImmersion j₂ c₂

local notation "K₁" => U₁.functionField
local notation "K₂" => U₂.functionField
local notation "p₁" => U₁.fromSpecStalk (genericPoint U₁)
local notation "p₂" => U₂.fromSpecStalk (genericPoint U₂)

-- Geometric generic base points and their full étale fundamental groups.
local notation "ξ₁" => U₁.genericExtensionMorphism Ω₁
local notation "ξ₂" => U₂.genericExtensionMorphism Ω₂
local notation "Π₁" => π₁ᵉᵗ(ξ₁)
local notation "Π₂" => π₁ᵉᵗ(ξ₂)
local notation "ρ₁" => (arithmeticFundamentalGroupHom k κ (j₁ ≫ c₁) ξ₁ :
  Π₁ →ₜ* (κ ≃ₐ[k] κ))
local notation "ρ₂" => (arithmeticFundamentalGroupHom k κ (j₂ ≫ c₂) ξ₂ :
  Π₂ →ₜ* (κ ≃ₐ[k] κ))
local notation "Δ₁" => (MonoidHom.ker (ContinuousMonoidHom.toMonoidHom ρ₁))
local notation "Δ₂" => (MonoidHom.ker (ContinuousMonoidHom.toMonoidHom ρ₂))

-- The first quotient abelianizes only the geometric subgroup, retaining G_k.
local notation "Π₁⁽¹⁾" => ArithmeticFirstQuotient Δ₁
local notation "Π₂⁽¹⁾" => ArithmeticFirstQuotient Δ₂
local notation "A₁" =>
  (MonoidHom.ker (ContinuousMonoidHom.toMonoidHom (arithmeticFirstProjection ρ₁)))
local notation "A₂" =>
  (MonoidHom.ker (ContinuousMonoidHom.toMonoidHom (arithmeticFirstProjection ρ₂)))

variable (sigma : Set ℕ) (p : ℕ+) [Fact (p : ℕ).Prime] (hpSigma : (p : ℕ) ∈ sigma)
  (q : ℕ) [CharP k q] (hpq : (p : ℕ) ≠ q)

variable
  (e : ArithmeticQuotient sigma
      (arithmeticFundamentalGroupHom k κ (j₁ ≫ c₁)
        (U₁.genericExtensionMorphism (SeparableClosure U₁.functionField))).toMonoidHom.ker ≃ₜ*
    ArithmeticQuotient sigma
      (arithmeticFundamentalGroupHom k κ (j₂ ≫ c₂)
        (U₂.genericExtensionMorphism (SeparableClosure U₂.functionField))).toMonoidHom.ker)
  (he : ∀ z, arithmeticProjection sigma
      (arithmeticFundamentalGroupHom k κ (j₂ ≫ c₂)
        (U₂.genericExtensionMorphism (SeparableClosure U₂.functionField))) (e z) =
    arithmeticProjection sigma
      (arithmeticFundamentalGroupHom k κ (j₁ ≫ c₁)
        (U₁.genericExtensionMorphism (SeparableClosure U₁.functionField))) z)
  (hhyperbolic₁ : 0 < 2 * (geometricGenus k c₁ : ℤ) - 2 +
    (Nat.card (GeometricBoundaryPoint k κ c₁ j₁) : ℤ))
  (hhyperbolic₂ : 0 < 2 * (geometricGenus k c₂ : ℤ) - 2 +
    (Nat.card (GeometricBoundaryPoint k κ c₂ j₂) : ℤ))
  (hthree : 3 ≤ Nat.card (GeometricBoundaryPoint k κ c₁ j₁))

include hpSigma hpq hhyperbolic₁ hhyperbolic₂ in
/-- The scheme maps and the first-quotient comparisons retained by mixed reconstruction. -/
def finiteFieldMixedReconstructionStatement : Prop :=
    let _ : Algebra k K₁ := (j₁ ≫ c₁).functionFieldAlgebra
    let _ : Algebra k Ω₁ := ((algebraMap K₁ Ω₁).comp (algebraMap k K₁)).toAlgebra
    let _ : IsScalarTower k K₁ Ω₁ := IsScalarTower.of_algebraMap_eq' rfl
    let _ : Algebra k K₂ := (j₂ ≫ c₂).functionFieldAlgebra
    let _ : Algebra k Ω₂ := ((algebraMap K₂ Ω₂).comp (algebraMap k K₂)).toAlgebra
    let _ : IsScalarTower k K₂ Ω₂ := IsScalarTower.of_algebraMap_eq' rfl
    let inputFirstEquiv : Π₁⁽¹⁾ ≃ₜ* Π₂⁽¹⁾ :=
      firstEquivOfMarked sigma ρ₁ ρ₂ e he
    let closedPointEquiv : closedPoints X₁ ≃ closedPoints X₂ :=
      closedBaseEquivOfMarkedSigma
        k κ Ω₁ Ω₂ c₁ c₂ j₁ j₂ sigma p hpSigma q hpq e he hhyperbolic₁ hhyperbolic₂
    ∃ (fieldEquiv : K₁ ≃+* K₂) (constantEquiv : k ≃+* k)
      (hconstants : ∀ x : k, fieldEquiv (algebraMap k K₁ x) = algebraMap k K₂ (constantEquiv x))
      (compactificationIso : X₁ ≅ X₂) (openIso : U₁ ≅ U₂)
      (hsource : p₁ ≫ openIso.hom = Spec.map (CommRingCat.ofHom fieldEquiv.symm.toRingHom) ≫ p₂)
      (closureEquiv : Ω₁ ≃+* Ω₂)
      (hclosure : ∀ x : K₁, closureEquiv (algebraMap K₁ Ω₁ x) = algebraMap K₂ Ω₂ (fieldEquiv x)),
      let schemeFirstEquiv : Π₁⁽¹⁾ ≃ₜ* Π₂⁽¹⁾ := schemeIsoFieldSourceFirstEquiv
        fieldEquiv closureEquiv hclosure p₁ p₂ openIso hsource
        k κ (j₁ ≫ c₁) (j₂ ≫ c₂)
        (fromSpecStalk_genericPoint_comp_base (j₁ ≫ c₁))
        (fromSpecStalk_genericPoint_comp_base (j₂ ≫ c₂)) constantEquiv hconstants
      (compactificationIso.hom ≫ c₂ ≫ Spec.map (CommRingCat.ofHom constantEquiv.toRingHom) = c₁) ∧
      (openIso.hom ≫ j₂ = j₁ ≫ compactificationIso.hom) ∧
      (∀ x : closedPoints X₁, compactificationIso.hom x.val = (closedPointEquiv x).val) ∧
      (∀ g : A₁,
        inputFirstEquiv g.val = schemeFirstEquiv g.val) ∧
      ∃ geometricConjugator : A₂,
        ∀ z : Π₁⁽¹⁾,
          schemeFirstEquiv z =
            geometricConjugator.val⁻¹ * inputFirstEquiv z * geometricConjugator.val

include hthree in
/-- Reconstruct a semilinear curve isomorphism realizing the first map
of the marked mixed input. On the geometric first kernel the maps agree
exactly; on the full arithmetic first quotient they differ by one
geometric inner conjugation. The closed-point map and generic-source
square are retained.

The input requires hyperbolicity, at least three geometric boundary
points, and a prime in `sigma` different from the characteristic.
`inputFirstEquiv` and `closedPointEquiv` are supplied by the same marked
isomorphism, while `schemeFirstEquiv` is induced by the reconstructed
scheme and separable-closure isomorphisms. -/
theorem finiteField_mixed_reconstruction :
    finiteFieldMixedReconstructionStatement k κ c₁ c₂ j₁ j₂ sigma p hpSigma q hpq
      e he hhyperbolic₁ hhyperbolic₂ := by
  delta finiteFieldMixedReconstructionStatement
  intro firstBase firstClosure firstTower secondBase secondClosure secondTower
    inputFirstEquiv closedPointEquiv
  let : Fintype k := Fintype.ofFinite k
  have : IsLocallyNoetherian X₁ := LocallyOfFiniteType.isLocallyNoetherian c₁
  have : IsLocallyNoetherian X₂ := LocallyOfFiniteType.isLocallyNoetherian c₂
  have : IsLocallyNoetherian U₁ := isLocallyNoetherian_of_isOpenImmersion j₁
  have : IsLocallyNoetherian U₂ := isLocallyNoetherian_of_isOpenImmersion j₂
  let firstSourcePresentation :=
    CurveModel.genericFieldSourceRatFuncAlgebra (j₁ ≫ c₁) p₁
      (fromSpecStalk_genericPoint_comp_base (j₁ ≫ c₁))
  let secondSourcePresentation :=
    CurveModel.genericFieldSourceRatFuncAlgebra (j₂ ≫ c₂) p₂
      (fromSpecStalk_genericPoint_comp_base (j₂ ≫ c₂))
  let firstRatFuncAlgebra : Algebra (RatFunc k) K₁ :=
    firstSourcePresentation.val
  let secondRatFuncAlgebra : Algebra (RatFunc k) K₂ :=
    secondSourcePresentation.val
  have firstRatFuncTower : IsScalarTower k (RatFunc k) K₁ :=
    firstSourcePresentation.property.1
  have secondRatFuncTower : IsScalarTower k (RatFunc k) K₂ :=
    secondSourcePresentation.property.1
  have firstFunctionField : FunctionField k K₁ :=
    firstSourcePresentation.property.2.1
  have secondFunctionField : FunctionField k K₂ :=
    secondSourcePresentation.property.2.1
  obtain ⟨fieldEquiv, geometricFieldEquiv, hgeometricFieldBase, ⟨i₀, hb₁, hb₂, hz₁, hz₂, hstages⟩,
      _horder, constantEquiv, hconstants, compactificationIso, openIso, hv, hclosed, hu, hsource⟩ :=
    exists_markedSchemeIso_with_constantStages k κ Ω₁ Ω₂ c₁ c₂ j₁ j₂
      sigma p hpSigma q hpq e he hhyperbolic₁ hhyperbolic₂ hthree
  let closureEquiv := geometricFieldIsoClosureEquiv k K₁ Ω₁ K₂ Ω₂ geometricFieldEquiv
  let hclosure := geometricFieldIsoClosureEquiv_base
    k K₁ Ω₁ K₂ Ω₂ geometricFieldEquiv fieldEquiv hgeometricFieldBase
  refine ⟨fieldEquiv, constantEquiv, hconstants, compactificationIso, openIso, hsource,
    closureEquiv, hclosure, ?_⟩
  intro schemeFirstEquiv
  have heS := schemeIsoFieldSourceFirstEquiv_over_base
    fieldEquiv closureEquiv hclosure p₁ p₂ openIso hsource
    k κ (j₁ ≫ c₁) (j₂ ≫ c₂)
    (fromSpecStalk_genericPoint_comp_base (j₁ ≫ c₁))
    (fromSpecStalk_genericPoint_comp_base (j₂ ≫ c₂)) constantEquiv hconstants
  let I : Type := GeometricArtinIndex k K₁ Ω₁
  let θ : I ≃o GeometricArtinIndex k K₂ Ω₂ :=
    geometricArtinIndexOrderIso k K₁ Ω₁ k K₂ Ω₂
  let L₁ : I → FiniteGaloisIntermediateField K₁ Ω₁ := geometricArtinStageField k K₁ Ω₁
  let L₂ : I → FiniteGaloisIntermediateField K₂ Ω₂ :=
    fun i => geometricArtinStageField k K₂ Ω₂ (θ i)
  let E : I → IntermediateField k κ :=
    fun i => (finiteConstantsInClosure k κ i.degree).toIntermediateField
  have constantsFinite (i : I) : Finite (E i) :=
    finite_finiteConstantsInClosure k κ i.degree
  let firstStageConstantAlgebra (i : I) : Algebra (E i) (L₁ i) :=
    constantDegreeStageConstantAlgebra k κ Ω₁ (j₁ ≫ c₁) i.degree
  let secondStageConstantAlgebra (i : I) : Algebra (E i) (L₂ i) :=
    constantDegreeStageConstantAlgebra k κ Ω₂ (j₂ ≫ c₂) i.degree
  have firstStageConstantTower (i : I) : IsScalarTower k (E i) (L₁ i) :=
    constantDegreeStageConstant_isScalarTower k κ Ω₁ (j₁ ≫ c₁) i.degree
  have secondStageConstantTower (i : I) : IsScalarTower k (E i) (L₂ i) :=
    constantDegreeStageConstant_isScalarTower k κ Ω₂ (j₂ ≫ c₂) i.degree
  let firstStageRatFuncAlgebras :
      ∀ i : I, Algebra (RatFunc (E i)) (L₁ i) :=
    fun i => constantStageRatFuncAlgebra k κ Ω₁ (j₁ ≫ c₁) i.degree
  let secondStageRatFuncAlgebras :
      ∀ i : I, Algebra (RatFunc (E i)) (L₂ i) :=
    fun i => constantStageRatFuncAlgebra k κ Ω₂ (j₂ ≫ c₂) i.degree
  have firstStageRatFuncTowers :
      ∀ i : I, IsScalarTower (E i) (RatFunc (E i)) (L₁ i) :=
    fun i => constantStageRatFuncTower k κ Ω₁ (j₁ ≫ c₁) i.degree
  have secondStageRatFuncTowers :
      ∀ i : I, IsScalarTower (E i) (RatFunc (E i)) (L₂ i) :=
    fun i => constantStageRatFuncTower k κ Ω₂ (j₂ ≫ c₂) i.degree
  have firstStageFunctionFields : ∀ i : I, FunctionField (E i) (L₁ i) :=
    fun i => constantStageFunctionField k κ Ω₁ (j₁ ≫ c₁) i.degree
  have secondStageFunctionFields : ∀ i : I, FunctionField (E i) (L₂ i) :=
    fun i => constantStageFunctionField k κ Ω₂ (j₂ ≫ c₂) i.degree
  have firstStagePrincipalDivisors :
      ∀ i : I, HasPrincipalDivisors (E i) (L₁ i) :=
    fun i => constantStagePrincipalDivisors k κ Ω₁ (j₁ ≫ c₁) i.degree
  have secondStagePrincipalDivisors :
      ∀ i : I, HasPrincipalDivisors (E i) (L₂ i) :=
    fun i => constantStagePrincipalDivisors k κ Ω₂ (j₂ ≫ c₂) i.degree
  have tailComparison := constantStageTailFullAbelianEquiv_eq_scheme
    (firstOriginalRatFuncTower := firstRatFuncTower)
    (secondOriginalRatFuncTower := secondRatFuncTower)
    k κ c₁ c₂ j₁ j₂ sigma p hpSigma q hpq
  have tailWitness := tailComparison e he hhyperbolic₁ hhyperbolic₂
    fieldEquiv geometricFieldEquiv hgeometricFieldBase openIso hsource constantEquiv hconstants
    (firstRatFuncAlgebras := firstStageRatFuncAlgebras)
    (firstRatFuncTowers := firstStageRatFuncTowers)
    (firstFunctionFields := firstStageFunctionFields)
    (firstDivisors := firstStagePrincipalDivisors)
    (secondRatFuncAlgebras := secondStageRatFuncAlgebras)
    (secondRatFuncTowers := secondStageRatFuncTowers)
    (secondFunctionFields := secondStageFunctionFields)
    (secondDivisors := secondStagePrincipalDivisors)
    i₀ hb₁ hb₂ hz₁ hz₂
  have htail := tailWitness (by
    intro i hi
    have hdegree : (i₀.degree : ℕ) ∣ (i.degree : ℕ) :=
      (geometricArtinIndex_le_iff_degree_dvd k K₁ Ω₁ i₀ i).mp hi
    have stageAtIndex := hstages i
    have hstage := stageAtIndex
      ((geometricArtinIndex_le_iff_degree_dvd k K₁ Ω₁ i₀ i).mpr hdegree)
    refine hstage.elim ?_
    intro stageEquiv properties
    refine ⟨stageEquiv, ?_, properties.2⟩
    have stageFunction := properties.1
    dsimp (config := { zetaDelta := true, instances := true }) only
      [L₁, L₂, θ, geometricArtinIndexOrderIso, ConstantStageRayData.native,
        ConstantStageRayData.constants, geometricArtinStageField,
        RayFunctionFieldData.ofFiniteExtension, stageRatFuncAlgebra,
        DFunLike.coe, instFunLikeOrderIso, RelIso.instFunLike, EquivLike.coe, Equiv.instEquivLike,
        SubsemiringClass.toCommSemiring, Field.toSemifield, Semifield.toCommSemiring,
        inferInstance] at stageFunction ⊢
    with_reducible exact stageFunction)
  have : T1Space Gal(κ/k) := @T2Space.t1Space _ (krullTopology k κ)
    (krullTopology_t2 (K := k) (L := κ))
  have : CompactSpace (ρ₁).toMonoidHom.ker :=
    ProCGroups.ContinuousMonoidHom.compactSpace_ker ρ₁
  have : CompactSpace (ρ₂).toMonoidHom.ker :=
    ProCGroups.ContinuousMonoidHom.compactSpace_ker ρ₂
  have markingOverBase (x : Π₁⁽¹⁾) :
      arithmeticFirstProjection ρ₂ (inputFirstEquiv x) = arithmeticFirstProjection ρ₁ x :=
    firstEquivOfMarked_over_base sigma ρ₁ ρ₂ e he x
  have firstPrincipalDivisors : HasPrincipalDivisors k K₁ :=
    CurveModel.genericFieldSource_hasPrincipalDivisors (j₁ ≫ c₁) p₁
      (fromSpecStalk_genericPoint_comp_base (j₁ ≫ c₁))
  have habelian : TopologicalAbelianization.congr inputFirstEquiv =
      TopologicalAbelianization.congr schemeFirstEquiv := by
    let : Algebra k K₁ := (baseToFunctionField (j₁ ≫ c₁)).toAlgebra
    let : Algebra k K₂ := (baseToFunctionField (j₂ ≫ c₂)).toAlgebra
    have : IsScalarTower k (RatFunc k) K₁ := firstRatFuncTower
    have : FunctionField k K₁ := firstFunctionField
    have : HasPrincipalDivisors k K₁ := firstPrincipalDivisors
    exact markedFirstAbelianEquiv_eq_schemeIso_of_closedBase
      k κ c₁ c₂ j₁ j₂ sigma p hpSigma q hpq e he hhyperbolic₁ hhyperbolic₂
      fieldEquiv constantEquiv hconstants openIso compactificationIso hu hsource
      closureEquiv hclosure hclosed
  have sourceSurjective := arithmeticFundamentalGroupHom_surjective k κ (j₁ ≫ c₁)
    (U₁.genericExtensionMorphism Ω₁)
  have detect := markedFirst_geometric_eq_and_inner_of_constantStageTail k κ ρ₁ ρ₂ sourceSurjective
  have detectForMaps := detect inputFirstEquiv schemeFirstEquiv markingOverBase heS
  have detectOnTail := detectForMaps K₁ Ω₁ i₀
  have firstComparison := detectOnTail (by
    intro i hi
    have hdegree : (i₀.degree : ℕ) ∣ (i.degree : ℕ) :=
      (geometricArtinIndex_le_iff_degree_dvd k K₁ Ω₁ i₀ i).mp hi
    exact htail i ((geometricArtinIndex_le_iff_degree_dvd k K₁ Ω₁ i₀ i).mpr hdegree)) habelian
  exact ⟨hv, hu, hclosed, firstComparison.1, firstComparison.2⟩

end AnabelianGeometry.FiniteField

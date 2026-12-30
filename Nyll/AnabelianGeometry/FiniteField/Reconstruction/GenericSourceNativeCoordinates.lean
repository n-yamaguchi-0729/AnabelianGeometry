/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.SourceClosurePointCoordinates
public import Nyll.AnabelianGeometry.FiniteField.RayClass.GenericMarkedRayReconstruction
public import Nyll.EtaleFundamentalGroups.GeometricFiber.FieldIsomorphismSource
public import Nyll.ProCGroups.Topologies.ContinuousMonoidHom
public import Nyll.AlgebraicCurves.Geometry.Curves.GeometricGenus
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.RayClass.FieldIsomorphismRayNaturality
public import Nyll.GaloisCohomology.Topology.FieldIsomorphismClosure

/-!
# Supplied generic fields in the original native function-field coordinates

The actual generic-stalk isomorphism identifies a supplied generic field
with the original function field. Extending that same isomorphism to the
native closures gives actual pointed group, first-cover, and closed-center
comparisons. The recovered closed-point map is unchanged: its comparison
is a consequence of the original equivariance uniqueness theorem.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale TopologicalSpace
open EtaleFundamentalGroups EtaleFundamentalGroups.Inertia
open ProCGroups.Abelian ProCGroups.Abelian.MixedAbelianProSigma

namespace AnabelianGeometry.FiniteField

section SingleSource

variable {U : Scheme} [IsIntegral U] [IsNormalIntegral U]
  {F : Type} [Field F] (p : Spec (.of F) ⟶ U) [IsDominant p] [IsPreimmersion p]

local notation "K" => U.functionField
local notation "Ω" => SeparableClosure K
local notation "N" => SeparableClosure F
local notation "r" => genericFieldSourceRingEquiv p

/-- The supplied field acts on the canonical native closure through the
inverse of its actual generic-stalk isomorphism. -/
@[reducible]
def sourceCanonicalNativeClosureAlgebra : Algebra F Ω :=
  GaloisCohomology.fieldIsoClosureAlgebra (r).symm

omit [IsNormalIntegral U] in
/-- The original native function-field closure is also a closure of the
actual supplied field for the specified coefficient map. -/
theorem sourceCanonicalNativeClosure_isSepClosure :
    let _ : Algebra F Ω := sourceCanonicalNativeClosureAlgebra p
    IsSepClosure F Ω := by
  intro suppliedAlgebra
  exact GaloisCohomology.fieldIsoClosure_isSepClosure (r).symm

omit [IsNormalIntegral U] in
/-- The actual supplied generic point in the canonical native closure
is the original canonical generic point, as a literal morphism. -/
theorem sourceCanonicalNativeClosure_point :
    let _ : Algebra F Ω := sourceCanonicalNativeClosureAlgebra p
    ξ F Ω ≫ p = U.genericExtensionMorphism Ω := by
  intro suppliedAlgebra
  rw [← genericFieldSourceIso_hom_fromSpecStalk p, ← Category.assoc]
  change (Spec.map (CommRingCat.ofHom (algebraMap F Ω)) ≫
    Spec.map (CommRingCat.ofHom (r).toRingHom)) ≫ U.fromSpecStalk (genericPoint U) = _
  rw [← Spec.map_comp]
  have hcoeff : CommRingCat.ofHom (r).toRingHom ≫
      CommRingCat.ofHom (algebraMap F Ω) = CommRingCat.ofHom (algebraMap K Ω) := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro x
    change algebraMap K Ω ((r).symm (r x)) = algebraMap K Ω x
    rw [(r).symm_apply_apply]
  rw [hcoeff]
  rfl

/-- The specified native closure comparison extends exactly the inverse
of the actual generic-stalk field coordinate. -/
def sourceCanonicalNativeClosureEquiv :
    let _ : Algebra F Ω := sourceCanonicalNativeClosureAlgebra p
    N ≃ₐ[F] Ω := by
  intro suppliedAlgebra
  exact AlgEquiv.ofCommutes (GaloisCohomology.nativeFieldIsoClosureEquiv (r).symm)
    (GaloisCohomology.nativeFieldIsoClosureEquiv_algebraMap (r).symm)

local notation "ε" => sourceCanonicalNativeClosureEquiv p

omit [IsNormalIntegral U] in
/-- The coefficient formula in the original function-field coordinate. -/
theorem sourceCanonicalNativeClosureEquiv_algebraMap (x : F) :
    let _ : Algebra F Ω := sourceCanonicalNativeClosureAlgebra p
    ε (algebraMap F N x) = algebraMap K Ω ((r).symm x) := by
  intro suppliedAlgebra
  exact (ε).commutes x

omit [IsNormalIntegral U] in
/-- The inverse closure coordinate retains every original function-field
coefficient through its actual supplied-field image. -/
theorem sourceCanonicalNativeClosureEquiv_symm_algebraMap (x : K) :
    let _ : Algebra F Ω := sourceCanonicalNativeClosureAlgebra p
    (ε).symm (algebraMap K Ω x) = algebraMap F N (r x) := by
  intro suppliedAlgebra
  apply (ε).injective
  rw [(ε).apply_symm_apply, sourceCanonicalNativeClosureEquiv_algebraMap, (r).symm_apply_apply]

local notation "s" => ξ F N ≫ p
local notation "x" => U.genericExtensionMorphism Ω

/-- The original supplied-source group in canonical native coordinates. -/
def sourceCanonicalNativeGroupEquiv : π₁ᵉᵗ(s) ≃ₜ* π₁ᵉᵗ(x) := by
  let _ : Algebra F Ω := sourceCanonicalNativeClosureAlgebra p
  have : IsSepClosure F Ω := sourceCanonicalNativeClosure_isSepClosure p
  exact sourceSuppliedCanonicalGroupEquiv p (sourceCanonicalNativeClosure_point p) ε

omit [IsNormalIntegral U] in
/-- The group coordinate comparison is the actual conjugation of native
absolute automorphisms by the specified closure map. -/
theorem sourceCanonicalNativeGroupEquiv_galois (σ : Gal(N/F)) :
    let _ : Algebra F Ω := sourceCanonicalNativeClosureAlgebra p
    sourceCanonicalNativeGroupEquiv p (fieldSourceAbsoluteGaloisHom F N p σ) =
      fieldSourceAbsoluteGaloisHom K Ω (U.fromSpecStalk (genericPoint U))
        (FunctionField.nativeFieldIsoGaloisEquiv (r).symm (ε).toRingEquiv
          (sourceCanonicalNativeClosureEquiv_algebraMap p) σ) := by
  intro suppliedAlgebra
  have : IsSepClosure F Ω := sourceCanonicalNativeClosure_isSepClosure p
  let _ : Algebra K F := genericFieldSourceFunctionFieldAlgebra p
  have : IsScalarTower K F Ω :=
    genericFieldSourceClosure_isScalarTower_of_point p (sourceCanonicalNativeClosure_point p)
  have h := sourceSuppliedCanonicalGroupEquiv_galois p
    (sourceCanonicalNativeClosure_point p) ε σ
  rw [absoluteGenericGaloisToFundamentalGroup_eq_fieldSourceAbsoluteGaloisHom] at h
  refine h.trans (congrArg (fieldSourceAbsoluteGaloisHom K Ω
    (U.fromSpecStalk (genericPoint U))) ?_)
  apply AlgEquiv.ext
  intro z
  exact (FunctionField.nativeFieldIsoGaloisEquiv_apply (r).symm (ε).toRingEquiv
    (sourceCanonicalNativeClosureEquiv_algebraMap p) σ z).symm

variable (k κ : Type) [Field k] [Finite k] [Field κ]
  [Algebra k κ] [IsSepClosure k κ] [IsAlgClosed κ]
  (f : U ⟶ Spec (.of k))

local notation "πs" => arithmeticFundamentalGroupHom k κ f s
local notation "πc" => arithmeticFundamentalGroupHom k κ f x
local notation "T" => sourceCanonicalNativeGroupEquiv p
local notation "hT" => sourceSuppliedCanonicalGroupEquiv_geometricKernel p
  (sourceCanonicalNativeClosure_point p) ε k κ f

omit [IsNormalIntegral U] in
/-- The same original arithmetic marking is unchanged. -/
theorem sourceCanonicalNativeGroupEquiv_arithmetic (g : π₁ᵉᵗ(s)) : πc (T g) = πs g := by
  let _ : Algebra F Ω := sourceCanonicalNativeClosureAlgebra p
  have : IsSepClosure F Ω := sourceCanonicalNativeClosure_isSepClosure p
  exact sourceSuppliedCanonicalGroupEquiv_arithmetic p
    (sourceCanonicalNativeClosure_point p) ε k κ f g

/-- The same source-coordinate map on the full first quotient. -/
def sourceCanonicalNativeFirstEquiv :
    ArithmeticFirstQuotient (πs).toMonoidHom.ker ≃ₜ*
      ArithmeticFirstQuotient (πc).toMonoidHom.ker := by
  let _ : Algebra F Ω := sourceCanonicalNativeClosureAlgebra p
  have : IsSepClosure F Ω := sourceCanonicalNativeClosure_isSepClosure p
  exact sourceSuppliedCanonicalFirstEquiv p (sourceCanonicalNativeClosure_point p) ε k κ f

omit [IsNormalIntegral U] in
/-- The first coordinate comparison retains each original group representative. -/
theorem sourceCanonicalNativeFirstEquiv_mk (g : π₁ᵉᵗ(s)) :
    sourceCanonicalNativeFirstEquiv p k κ f (arithmeticFirstMk (πs).toMonoidHom.ker g) =
      arithmeticFirstMk (πc).toMonoidHom.ker (T g) := rfl

/-- The same source-coordinate map on the original mixed quotient. -/
def sourceCanonicalNativeMixedEquiv (sigma : Set ℕ) :
    ArithmeticQuotient sigma (πs).toMonoidHom.ker ≃ₜ*
      ArithmeticQuotient sigma (πc).toMonoidHom.ker := by
  let _ : Algebra F Ω := sourceCanonicalNativeClosureAlgebra p
  have : IsSepClosure F Ω := sourceCanonicalNativeClosure_isSepClosure p
  exact arithmeticCongr sigma (πs).toMonoidHom.ker (πc).toMonoidHom.ker T hT

omit [IsNormalIntegral U] in
/-- The mixed coordinate change retains the original arithmetic label. -/
theorem sourceCanonicalNativeMixedEquiv_over_base (sigma : Set ℕ)
    (g : ArithmeticQuotient sigma (πs).toMonoidHom.ker) :
    arithmeticProjection sigma πc (sourceCanonicalNativeMixedEquiv p k κ f sigma g) =
      arithmeticProjection sigma πs g := by
  let _ : Algebra F Ω := sourceCanonicalNativeClosureAlgebra p
  have : IsSepClosure F Ω := sourceCanonicalNativeClosure_isSepClosure p
  exact arithmeticCongr_over_base sigma πs πc T hT
    (sourceCanonicalNativeGroupEquiv_arithmetic p k κ f) g

omit [IsNormalIntegral U] in
/-- The mixed and full first coordinate changes retain the same representative. -/
theorem sourceCanonicalNativeMixedEquiv_first (sigma : Set ℕ)
    (g : ArithmeticQuotient sigma (πs).toMonoidHom.ker) :
    firstProjection (πc).toMonoidHom.ker sigma
        (sourceCanonicalNativeMixedEquiv p k κ f sigma g) =
      sourceCanonicalNativeFirstEquiv p k κ f
        (firstProjection (πs).toMonoidHom.ker sigma g) := by
  let _ : Algebra F Ω := sourceCanonicalNativeClosureAlgebra p
  have : IsSepClosure F Ω := sourceCanonicalNativeClosure_isSepClosure p
  exact arithmeticCongr_firstProjection sigma (πs).toMonoidHom.ker (πc).toMonoidHom.ker T hT g

variable {C : Scheme} [IsIntegral C] (j : U ⟶ C) [IsOpenImmersion j]

local notation "πn" => arithmeticFundamentalGroupHom k κ f (U.genericExtensionMorphism N)
local notation "A" => sourceGenericPointFirstEquiv p k κ f
local notation "D" => sourceCanonicalNativeFirstEquiv p k κ f

/-- The actual first-cover closed points under the same native field coordinate. -/
def sourceCanonicalNativeClosedPointEquiv :
    let _ : Algebra K N := genericFieldSourceClosureAlgebra p N
    let _ : IsSepClosure K N := genericFieldSourceClosure_isSepClosure p N
    FirstCoverClosedPoint j N πn ≃ FirstCoverClosedPoint j Ω πc := by
  intro nativeAlgebra nativeClosure
  let _ : Algebra F Ω := sourceCanonicalNativeClosureAlgebra p
  have : IsSepClosure F Ω := sourceCanonicalNativeClosure_isSepClosure p
  exact sourceClosureClosedPointEquiv p (sourceCanonicalNativeClosure_point p) ε k κ f j

omit [IsIntegral C] [IsNormalIntegral U] in
/-- Every original closed center is unchanged by the field coordinate. -/
theorem sourceCanonicalNativeClosedPointEquiv_base :
    let _ : Algebra K N := genericFieldSourceClosureAlgebra p N
    let _ : IsSepClosure K N := genericFieldSourceClosure_isSepClosure p N
    ∀ z : FirstCoverClosedPoint j N πn,
    firstCoverClosedPointBase j Ω πc (sourceCanonicalNativeClosedPointEquiv p k κ f j z) =
      firstCoverClosedPointBase j N πn z := by
  intro nativeAlgebra nativeClosure z
  let _ : Algebra F Ω := sourceCanonicalNativeClosureAlgebra p
  have : IsSepClosure F Ω := sourceCanonicalNativeClosure_isSepClosure p
  exact Subtype.ext (sourceClosureClosedPointEquiv_base p
    (sourceCanonicalNativeClosure_point p) ε k κ f j z)

omit [IsIntegral C] in
/-- Equivariance is measured by the same supplied-source first element
on both canonical point coordinates. -/
theorem sourceCanonicalNativeClosedPointEquiv_source_smul
    (g : ArithmeticFirstQuotient (πs).toMonoidHom.ker) :
    let _ : Algebra K N := genericFieldSourceClosureAlgebra p N
    let _ : IsSepClosure K N := genericFieldSourceClosure_isSepClosure p N
    ∀ z : FirstCoverClosedPoint j N πn,
    sourceCanonicalNativeClosedPointEquiv p k κ f j (A g • z) =
      D g • sourceCanonicalNativeClosedPointEquiv p k κ f j z := by
  intro nativeAlgebra nativeClosure z
  let _ : Algebra F Ω := sourceCanonicalNativeClosureAlgebra p
  have : IsSepClosure F Ω := sourceCanonicalNativeClosure_isSepClosure p
  have h := sourceClosureClosedPointEquiv_smul p
    (sourceCanonicalNativeClosure_point p) ε k κ f j (A g) z
  change sourceCanonicalNativeClosedPointEquiv p k κ f j (A g • z) =
    D ((A).symm (A g)) • sourceCanonicalNativeClosedPointEquiv p k κ f j z at h
  rw [(A).symm_apply_apply] at h
  exact h

end SingleSource

section TwoSources

variable (k κ : Type) [Field k] [Fintype k] [Field κ]
  [Algebra k κ] [IsSepClosure k κ] [IsSepClosed κ] [IsAlgClosed κ]
  {X₁ X₂ U₁ U₂ : Scheme}
  [IsIntegral X₁] [IsNormalIntegral X₁] [IsIntegral X₂] [IsNormalIntegral X₂]
  [IsAffine U₁] [IsIntegral U₁] [IsNormalIntegral U₁]
  [IsAffine U₂] [IsIntegral U₂] [IsNormalIntegral U₂]
  (c₁ : X₁ ⟶ Spec (.of k)) (c₂ : X₂ ⟶ Spec (.of k))
  [IsProper c₁] [SmoothOfRelativeDimension 1 c₁] [GeometricallyIntegral c₁]
  [IsProper c₂] [SmoothOfRelativeDimension 1 c₂] [GeometricallyIntegral c₂]
  (j₁ : U₁ ⟶ X₁) (j₂ : U₂ ⟶ X₂) [IsOpenImmersion j₁] [IsOpenImmersion j₂]
  [GeometricallyConnected (j₁ ≫ c₁)] [GeometricallyConnected (j₂ ≫ c₂)]
  {F₁ F₂ : Type} [Field F₁] [Field F₂]
  (p₁ : Spec (.of F₁) ⟶ U₁) [IsDominant p₁] [IsPreimmersion p₁]
  (p₂ : Spec (.of F₂) ⟶ U₂) [IsDominant p₂] [IsPreimmersion p₂]
  (sigma : Set ℕ)

local notation "K₁" => U₁.functionField
local notation "K₂" => U₂.functionField
local notation "Ω₁" => SeparableClosure K₁
local notation "Ω₂" => SeparableClosure K₂
local notation "N₁" => SeparableClosure F₁
local notation "N₂" => SeparableClosure F₂
local notation "πs₁" => arithmeticFundamentalGroupHom k κ (j₁ ≫ c₁) (ξ F₁ N₁ ≫ p₁)
local notation "πs₂" => arithmeticFundamentalGroupHom k κ (j₂ ≫ c₂) (ξ F₂ N₂ ≫ p₂)
local notation "πc₁" => arithmeticFundamentalGroupHom k κ (j₁ ≫ c₁) (U₁.genericExtensionMorphism Ω₁)
local notation "πc₂" => arithmeticFundamentalGroupHom k κ (j₂ ≫ c₂) (U₂.genericExtensionMorphism Ω₂)
local notation "Q₁" => sourceCanonicalNativeMixedEquiv p₁ k κ (j₁ ≫ c₁) sigma
local notation "Q₂" => sourceCanonicalNativeMixedEquiv p₂ k κ (j₂ ≫ c₂) sigma
local notation "D₁" => sourceCanonicalNativeFirstEquiv p₁ k κ (j₁ ≫ c₁)
local notation "D₂" => sourceCanonicalNativeFirstEquiv p₂ k κ (j₂ ≫ c₂)

variable (e : ArithmeticQuotient sigma ((arithmeticFundamentalGroupHom k κ (j₁ ≫ c₁)
  (ξ F₁(SeparableClosure F₁) ≫ p₁))).toMonoidHom.ker ≃ₜ*
    ArithmeticQuotient sigma ((arithmeticFundamentalGroupHom k κ (j₂ ≫ c₂)
      (ξ F₂(SeparableClosure F₂) ≫ p₂))).toMonoidHom.ker)
  (he : ∀ x, arithmeticProjection sigma (arithmeticFundamentalGroupHom k κ (j₂ ≫ c₂)
    (ξ F₂(SeparableClosure F₂) ≫ p₂)) (e x) =
      arithmeticProjection sigma (arithmeticFundamentalGroupHom k
        κ (j₁ ≫ c₁) (ξ F₁(SeparableClosure F₁) ≫ p₁)) x)

/-- The supplied marked map in the canonical native function-field closures. -/
def genericNativeCanonicalMarkedEquiv :
    ArithmeticQuotient sigma (πc₁).toMonoidHom.ker ≃ₜ*
      ArithmeticQuotient sigma (πc₂).toMonoidHom.ker :=
  (Q₁).symm.trans (e.trans Q₂)

local notation "eC" => genericNativeCanonicalMarkedEquiv
  k κ c₁ c₂ j₁ j₂ p₁ p₂ sigma e

omit [IsSepClosed κ] [IsIntegral X₁] [IsNormalIntegral X₁]
    [IsIntegral X₂] [IsNormalIntegral X₂] [IsAffine U₁] [IsAffine U₂]
    [IsNormalIntegral U₁] [IsNormalIntegral U₂]
    [IsProper c₁] [SmoothOfRelativeDimension 1 c₁] [GeometricallyIntegral c₁]
    [IsProper c₂] [SmoothOfRelativeDimension 1 c₂] [GeometricallyIntegral c₂]
    [IsOpenImmersion j₁] [IsOpenImmersion j₂]
    [GeometricallyConnected (j₁ ≫ c₁)] [GeometricallyConnected (j₂ ≫ c₂)] in
include he in
/-- The same finite arithmetic label is retained in canonical native coordinates. -/
theorem genericNativeCanonicalMarkedEquiv_over_base
    (x : ArithmeticQuotient sigma (πc₁).toMonoidHom.ker) :
    arithmeticProjection sigma πc₂ (eC x) = arithmeticProjection sigma πc₁ x := by
  change arithmeticProjection sigma πc₂ (Q₂ (e ((Q₁).symm x))) = _
  rw [sourceCanonicalNativeMixedEquiv_over_base, he]
  have h := sourceCanonicalNativeMixedEquiv_over_base p₁ k κ (j₁ ≫ c₁) sigma ((Q₁).symm x)
  rw [(Q₁).apply_symm_apply] at h
  exact h.symm

local notation "heC" => genericNativeCanonicalMarkedEquiv_over_base
  k κ c₁ c₂ j₁ j₂ p₁ p₂ sigma e he
local notation "eS¹" => firstEquivOfMarked sigma πs₁ πs₂ e he
local notation "eC¹" => firstEquivOfMarked sigma πc₁ πc₂ eC heC

omit [IsSepClosed κ] [IsIntegral X₁] [IsNormalIntegral X₁]
    [IsIntegral X₂] [IsNormalIntegral X₂] [IsAffine U₁] [IsAffine U₂]
    [IsNormalIntegral U₁] [IsNormalIntegral U₂]
    [IsProper c₁] [SmoothOfRelativeDimension 1 c₁] [GeometricallyIntegral c₁]
    [IsProper c₂] [SmoothOfRelativeDimension 1 c₂] [GeometricallyIntegral c₂]
    [IsOpenImmersion j₁] [IsOpenImmersion j₂]
    [GeometricallyConnected (j₁ ≫ c₁)] [GeometricallyConnected (j₂ ≫ c₂)] in
/-- The original full first map commutes with the actual source field coordinates. -/
theorem genericNativeCanonicalMarkedEquiv_first
    (x : ArithmeticFirstQuotient (πs₁).toMonoidHom.ker) :
    D₂ (eS¹ x) = eC¹ (D₁ x) := by
  obtain ⟨z, rfl⟩ := firstProjection_surjective (πs₁).toMonoidHom.ker sigma x
  have hcompare : eC (Q₁ z) = Q₂ (e z) := by
    change Q₂ (e ((Q₁).symm (Q₁ z))) = _
    rw [(Q₁).symm_apply_apply]
  calc
    D₂ (eS¹ (firstProjection (πs₁).toMonoidHom.ker sigma z)) =
        firstProjection (πc₂).toMonoidHom.ker sigma (Q₂ (e z)) := by
      rw [firstEquivOfMarked_firstProjection]
      exact (sourceCanonicalNativeMixedEquiv_first p₂ k κ (j₂ ≫ c₂) sigma (e z)).symm
    _ = firstProjection (πc₂).toMonoidHom.ker sigma (eC (Q₁ z)) :=
      congrArg (firstProjection (πc₂).toMonoidHom.ker sigma) hcompare.symm
    _ = eC¹ (firstProjection (πc₁).toMonoidHom.ker sigma (Q₁ z)) :=
      (firstEquivOfMarked_firstProjection sigma πc₁ πc₂ eC heC (Q₁ z)).symm
    _ = eC¹ (D₁ (firstProjection (πs₁).toMonoidHom.ker sigma z)) :=
      congrArg eC¹ (sourceCanonicalNativeMixedEquiv_first p₁ k κ (j₁ ≫ c₁) sigma z)

local notation "πn₁" => arithmeticFundamentalGroupHom k κ (j₁ ≫ c₁) (U₁.genericExtensionMorphism N₁)
local notation "πn₂" => arithmeticFundamentalGroupHom k κ (j₂ ≫ c₂) (U₂.genericExtensionMorphism N₂)
local notation "A₁" => sourceGenericPointFirstEquiv p₁ k κ (j₁ ≫ c₁)
local notation "A₂" => sourceGenericPointFirstEquiv p₂ k κ (j₂ ≫ c₂)
local notation "B₁" => sourceCanonicalNativeClosedPointEquiv p₁ k κ (j₁ ≫ c₁) j₁
local notation "B₂" => sourceCanonicalNativeClosedPointEquiv p₂ k κ (j₂ ≫ c₂) j₂

variable (p : ℕ+) [Fact (p : ℕ).Prime] (hpSigma : (p : ℕ) ∈ sigma)
  (q : ℕ) [CharP k q] (hpq : (p : ℕ) ≠ q)
  (hhyper₁ : 0 < 2 * (AlgebraicGeometry.SmoothProperCurve.geometricGenus k c₁ : ℤ) - 2 +
    (Nat.card (GeometricBoundaryPoint k κ c₁ j₁) : ℤ))
  (hhyper₂ : 0 < 2 * (AlgebraicGeometry.SmoothProperCurve.geometricGenus k c₂ : ℤ) - 2 +
    (Nat.card (GeometricBoundaryPoint k κ c₂ j₂) : ℤ))

include hpSigma hpq hhyper₁ hhyper₂ in
/-- The recovered original closed-point map is independent of changing
the actual supplied generic field to the canonical function-field coordinate.
The proof uses equivariance uniqueness, rather than assuming compatibility
of independently reconstructed point choices. -/
theorem genericNativeCanonicalMarkedEquiv_closedBase :
    genericMarkedClosedBaseEquivOfSigma k κ c₁ c₂ j₁ j₂ p₁ p₂
        sigma p hpSigma q hpq e he hhyper₁ hhyper₂ =
      closedBaseEquivOfMarkedSigma k κ Ω₁ Ω₂ c₁ c₂ j₁ j₂
        sigma p hpSigma q hpq eC heC hhyper₁ hhyper₂ := by
  let _ : Algebra K₁ N₁ := genericFieldSourceClosureAlgebra p₁ N₁
  let _ : Algebra K₂ N₂ := genericFieldSourceClosureAlgebra p₂ N₂
  have : IsSepClosure K₁ N₁ := genericFieldSourceClosure_isSepClosure p₁ N₁
  have : IsSepClosure K₂ N₂ := genericFieldSourceClosure_isSepClosure p₂ N₂
  let H := firstCoverClosedPointEquivOfMarkedSigma k κ Ω₁ Ω₂ c₁ c₂ j₁ j₂
    sigma p hpSigma q hpq eC heC hhyper₁ hhyper₂
  let F := (B₁).trans (H.trans (B₂).symm)
  have hBinv (g : ArithmeticFirstQuotient (πs₂).toMonoidHom.ker)
      (z : FirstCoverClosedPoint j₂ Ω₂ πc₂) :
      (B₂).symm (D₂ g • z) = A₂ g • (B₂).symm z := by
    apply (B₂).injective
    rw [(B₂).apply_symm_apply, sourceCanonicalNativeClosedPointEquiv_source_smul,
      (B₂).apply_symm_apply]
  have hF (g : ArithmeticFirstQuotient (πs₁).toMonoidHom.ker)
      (z : FirstCoverClosedPoint j₁ N₁ πn₁) :
      F (A₁ g • z) = A₂ (eS¹ g) • F z := by
    change (B₂).symm (H (B₁ (A₁ g • z))) = A₂ (eS¹ g) • (B₂).symm (H (B₁ z))
    have hleft := sourceCanonicalNativeClosedPointEquiv_source_smul
      p₁ k κ (j₁ ≫ c₁) j₁ g z
    have hH : H (D₁ g • B₁ z) = eC¹ (D₁ g) • H (B₁ z) :=
      firstCoverClosedPointMapOfMarkedSigma_smul k κ Ω₁ Ω₂ c₁ c₂ j₁ j₂
        sigma p hpSigma q hpq eC heC hhyper₁ hhyper₂ (D₁ g) (B₁ z)
    have hfirst := genericNativeCanonicalMarkedEquiv_first
      k κ c₁ c₂ j₁ j₂ p₁ p₂ sigma e he g
    calc
      (B₂).symm (H (B₁ (A₁ g • z))) = (B₂).symm (H (D₁ g • B₁ z)) :=
        congrArg (fun w : FirstCoverClosedPoint j₁ Ω₁ πc₁ => (B₂).symm (H w)) hleft
      _ = (B₂).symm (eC¹ (D₁ g) • H (B₁ z)) := congrArg (B₂).symm hH
      _ = (B₂).symm (D₂ (eS¹ g) • H (B₁ z)) :=
        congrArg (fun a : ArithmeticFirstQuotient (πc₂).toMonoidHom.ker =>
          (B₂).symm (a • H (B₁ z))) hfirst.symm
      _ = A₂ (eS¹ g) • (B₂).symm (H (B₁ z)) := hBinv (eS¹ g) (H (B₁ z))
  apply Equiv.ext
  intro y
  obtain ⟨z, rfl⟩ := firstCoverClosedPointBase_surjective j₁ N₁ πn₁ y
  let _ : Algebra k F₁ := (Spec.preimage (p₁ ≫ (j₁ ≫ c₁))).hom.toAlgebra
  let _ : Algebra k F₂ := (Spec.preimage (p₂ ≫ (j₂ ≫ c₂))).hom.toAlgebra
  have hn := genericMarkedClosedBaseEquivOfSigma_base_of_equivariant
    k κ c₁ c₂ j₁ j₂ p₁ p₂ sigma p hpSigma q hpq e he hhyper₁ hhyper₂ F hF z
  have hc := closedBaseEquivOfMarkedSigma_base k κ Ω₁ Ω₂ c₁ c₂ j₁ j₂
    sigma p hpSigma q hpq eC heC hhyper₁ hhyper₂ (B₁ z)
  rw [sourceCanonicalNativeClosedPointEquiv_base] at hc
  refine hn.trans ((sourceCanonicalNativeClosedPointEquiv_base p₂ k κ (j₂ ≫ c₂) j₂ (F z)).symm.trans
    ?_)
  change firstCoverClosedPointBase j₂ Ω₂ πc₂ (B₂ ((B₂).symm (H (B₁ z)))) = _
  rw [(B₂).apply_symm_apply]
  exact hc.symm

end TwoSources

end AnabelianGeometry.FiniteField

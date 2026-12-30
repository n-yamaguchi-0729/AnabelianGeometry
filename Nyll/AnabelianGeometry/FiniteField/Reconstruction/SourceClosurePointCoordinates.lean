/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.GenericSourceMarkedCoordinates
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.SuppliedClosureMarkedTransport
public import Nyll.AnabelianGeometry.FiniteField.PointSections.MarkedClosedPointReconstruction
public import Nyll.EtaleFundamentalGroups.Inertia.FirstCoverClosureComparison
public import Nyll.EtaleFundamentalGroups.GeometricFiber.FieldSourceClosureComparison
public import Nyll.ProCGroups.Topologies.ContinuousMonoidHom
public import Nyll.GaloisCohomology.Topology.FiniteFieldAbelian

/-!
# Native and supplied closure coordinates on the same original points

The specified equivalence of field closures and the actual equality of the
supplied generic point determine all scalar and group comparisons. The
first-cover point comparison uses their literal Galois square and the
original normalization source isomorphism. Its center is unchanged.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open CategoryTheory.PreGaloisCategory EtaleFundamentalGroups EtaleFundamentalGroups.Inertia
open ProCGroups.Abelian ProCGroups.Abelian.MixedAbelianProSigma

namespace AnabelianGeometry.FiniteField

variable {U : Scheme} [IsIntegral U] [IsNormalIntegral U]
  {F Ω : Type} [Field F] [Field Ω]
  (p : Spec (.of F) ⟶ U) [IsDominant p] [IsPreimmersion p]
  [Algebra F Ω] [IsSepClosure F Ω] [IsSepClosed Ω]
  [Algebra U.functionField Ω] [IsSepClosure U.functionField Ω]
  (hpoint : ξ F Ω ≫ p = U.genericExtensionMorphism Ω)
  (eΩ : SeparableClosure F ≃ₐ[F] Ω)

local notation "Ω₀" => SeparableClosure F
local notation "s" => ξ F Ω₀ ≫ p
local notation "t" => ξ F Ω ≫ p
local notation "x₀" => U.genericExtensionMorphism Ω₀
local notation "x" => U.genericExtensionMorphism Ω
local notation "B₀" => sourceGenericPointGroupEquiv p
local notation "B" => continuousConjAut (eqToIso (congrArg fiber hpoint))

/-- The original generic-stalk coefficients make the specified closure
equivalence an equivalence over the canonical function field. -/
def sourceClosureFunctionFieldEquiv :
    let _ : Algebra U.functionField Ω₀ := genericFieldSourceClosureAlgebra p Ω₀
    Ω₀ ≃ₐ[U.functionField] Ω := by
  intro nativeAlgebra
  let _ : Algebra U.functionField F := genericFieldSourceFunctionFieldAlgebra p
  let _ : IsScalarTower U.functionField F Ω₀ :=
    genericFieldSourceClosure_isScalarTower p Ω₀
  let _ : IsScalarTower U.functionField F Ω :=
    genericFieldSourceClosure_isScalarTower_of_point p hpoint
  exact eΩ.restrictScalars U.functionField

/-- The native supplied source is compared with the actual canonical
generic point in the specified ambient closure. -/
def sourceSuppliedCanonicalGroupEquiv : π₁ᵉᵗ(s) ≃ₜ* π₁ᵉᵗ(x) :=
  (fieldSourceClosureGroupEquiv p eΩ).trans B

omit [IsNormalIntegral U] in
/-- Every source automorphism retains its literal conjugate and scalar
restriction in the supplied canonical coordinate. -/
theorem sourceSuppliedCanonicalGroupEquiv_galois (σ : Gal(Ω₀/F)) :
    let _ : Algebra U.functionField F := genericFieldSourceFunctionFieldAlgebra p
    let _ : IsScalarTower U.functionField F Ω :=
      genericFieldSourceClosure_isScalarTower_of_point p hpoint
    sourceSuppliedCanonicalGroupEquiv p hpoint eΩ
        (fieldSourceAbsoluteGaloisHom F Ω₀ p σ) =
      absoluteGenericGaloisToFundamentalGroup U Ω
        ((AlgEquiv.autCongr eΩ σ).restrictScalars U.functionField) := by
  intro sourceAlgebra suppliedTower
  change B (fieldSourceClosureGroupEquiv p eΩ
    (fieldSourceAbsoluteGaloisHom F Ω₀ p σ)) = _
  rw [fieldSourceClosureGroupEquiv_galois]
  have h := fieldSourceAbsoluteGaloisHom_eqToIso U.functionField F Ω
    p (U.fromSpecStalk (genericPoint U)) hpoint (AlgEquiv.autCongr eΩ σ)
  exact h.trans (DFunLike.congr_fun
    (absoluteGenericGaloisToFundamentalGroup_eq_fieldSourceAbsoluteGaloisHom U Ω)
      ((AlgEquiv.autCongr eΩ σ).restrictScalars U.functionField)).symm

omit [IsNormalIntegral U] in
private theorem sourceGenericPointGroupEquiv_galois (σ : Gal(Ω₀/F)) :
    let _ : Algebra U.functionField F := genericFieldSourceFunctionFieldAlgebra p
    let _ : Algebra U.functionField Ω₀ := genericFieldSourceClosureAlgebra p Ω₀
    let _ : IsScalarTower U.functionField F Ω₀ :=
      genericFieldSourceClosure_isScalarTower p Ω₀
    let _ : IsSepClosure U.functionField Ω₀ := genericFieldSourceClosure_isSepClosure p Ω₀
    B₀ (fieldSourceAbsoluteGaloisHom F Ω₀ p σ) =
      absoluteGenericGaloisToFundamentalGroup U Ω₀ (σ.restrictScalars U.functionField) := by
  intro sourceAlgebra nativeAlgebra nativeTower nativeClosure
  have h := fieldSourceAbsoluteGaloisHom_eqToIso U.functionField F Ω₀
    p (U.fromSpecStalk (genericPoint U)) (genericFieldSourceClosure_point p Ω₀) σ
  exact h.trans (DFunLike.congr_fun
    (absoluteGenericGaloisToFundamentalGroup_eq_fieldSourceAbsoluteGaloisHom U Ω₀)
      (σ.restrictScalars U.functionField)).symm

variable (k κ : Type) [Field k] [Finite k] [Field κ]
  [Algebra k κ] [IsSepClosure k κ] [IsAlgClosed κ]
  (f : U ⟶ Spec (.of k))

local notation "πs" => arithmeticFundamentalGroupHom k κ f s
local notation "π₀" => arithmeticFundamentalGroupHom k κ f x₀
local notation "π" => arithmeticFundamentalGroupHom k κ f x
local notation "T" => sourceSuppliedCanonicalGroupEquiv p hpoint eΩ

omit [IsNormalIntegral U] [IsDominant p] [IsPreimmersion p]
    [IsSepClosure F Ω] [IsSepClosure U.functionField Ω] in
/-- The actual closure and point comparisons preserve the original
finite-field arithmetic label. -/
theorem sourceSuppliedCanonicalGroupEquiv_arithmetic (g : π₁ᵉᵗ(s)) :
    π (T g) = πs g := by
  obtain ⟨b, hb⟩ := ArithmeticIsomorphisms.arithmeticFundamentalGroupHom_fiberIso_conjugate
    k κ f t x (eqToIso (congrArg fiber hpoint))
  exact (hb (fieldSourceClosureGroupEquiv p eΩ g)).trans
    ((GaloisCohomology.galois_conjugation_eq_of_finite_base k κ b
      (arithmeticFundamentalGroupHom k κ f t (fieldSourceClosureGroupEquiv p eΩ g))).trans
        (fieldSourceClosureGroupEquiv_arithmetic k κ f p eΩ g))

omit [IsNormalIntegral U] [IsDominant p] [IsPreimmersion p]
    [IsSepClosure F Ω] [IsSepClosure U.functionField Ω] in
/-- The original geometric kernels correspond through that same map. -/
theorem sourceSuppliedCanonicalGroupEquiv_geometricKernel :
    (πs).toMonoidHom.ker.map (T).toMonoidHom = (π).toMonoidHom.ker := by
  ext g
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact (sourceSuppliedCanonicalGroupEquiv_arithmetic p hpoint eΩ k κ f a).trans ha
  · intro hg
    refine ⟨(T).symm g, ?_, (T).apply_symm_apply g⟩
    have h := sourceSuppliedCanonicalGroupEquiv_arithmetic p hpoint eΩ k κ f ((T).symm g)
    rw [(T).apply_symm_apply] at h
    exact h.symm.trans hg

/-- The original full first quotients in the native-source and supplied
canonical coordinates. -/
def sourceSuppliedCanonicalFirstEquiv :
    ArithmeticFirstQuotient (πs).toMonoidHom.ker ≃ₜ*
      ArithmeticFirstQuotient (π).toMonoidHom.ker :=
  arithmeticFirstCongr (πs).toMonoidHom.ker (π).toMonoidHom.ker T
    (sourceSuppliedCanonicalGroupEquiv_geometricKernel p hpoint eΩ k κ f)

omit [IsNormalIntegral U] [IsDominant p] [IsPreimmersion p]
    [IsSepClosure F Ω] [IsSepClosure U.functionField Ω] in
/-- The first comparison keeps each original source representative. -/
theorem sourceSuppliedCanonicalFirstEquiv_mk (g : π₁ᵉᵗ(s)) :
    sourceSuppliedCanonicalFirstEquiv p hpoint eΩ k κ f
        (arithmeticFirstMk (πs).toMonoidHom.ker g) =
      arithmeticFirstMk (π).toMonoidHom.ker (T g) := rfl

local notation "D" => sourceSuppliedCanonicalFirstEquiv p hpoint eΩ k κ f
local notation "A" => sourceGenericPointFirstEquiv p k κ f

/-- Both canonical generic points in their actual original closures. -/
def sourceClosureCanonicalFirstEquiv :
    let _ : Algebra U.functionField Ω₀ := genericFieldSourceClosureAlgebra p Ω₀
    let _ : IsSepClosure U.functionField Ω₀ := genericFieldSourceClosure_isSepClosure p Ω₀
    ArithmeticFirstQuotient (π₀).toMonoidHom.ker ≃ₜ*
      ArithmeticFirstQuotient (π).toMonoidHom.ker := by
  intro nativeAlgebra nativeClosure
  exact (A).symm.trans D

local notation "Q" => sourceClosureCanonicalFirstEquiv p hpoint eΩ k κ f

omit [IsNormalIntegral U] in
/-- Its literal generic-Galois square is induced by the specified field
equivalence, including the canonical generic-stalk coefficients. -/
theorem sourceClosureCanonicalFirstEquiv_galois :
    let _ : Algebra U.functionField Ω₀ := genericFieldSourceClosureAlgebra p Ω₀
    let _ : IsSepClosure U.functionField Ω₀ := genericFieldSourceClosure_isSepClosure p Ω₀
    ∀ σ : Gal(Ω₀/U.functionField),
    Q (firstNormalizationGaloisMap Ω₀ π₀ σ) =
      firstNormalizationGaloisMap Ω π
        (AlgEquiv.autCongr (sourceClosureFunctionFieldEquiv p hpoint eΩ) σ) := by
  intro nativeAlgebra nativeClosure σ
  let _ : Algebra U.functionField F := genericFieldSourceFunctionFieldAlgebra p
  let _ : IsScalarTower U.functionField F Ω₀ :=
    genericFieldSourceClosure_isScalarTower p Ω₀
  let _ : IsScalarTower U.functionField F Ω :=
    genericFieldSourceClosure_isScalarTower_of_point p hpoint
  let δ : Gal(Ω₀/F) := AlgEquiv.extendScalarsHomOfSurjective
    (R := U.functionField) (S := F) (genericFieldSourceRingEquiv p).surjective σ
  have hδ : δ.restrictScalars U.functionField = σ := by
    apply AlgEquiv.ext
    intro a
    rfl
  have hn : A (arithmeticFirstMk (πs).toMonoidHom.ker
      (fieldSourceAbsoluteGaloisHom F Ω₀ p δ)) =
        firstNormalizationGaloisMap Ω₀ π₀ σ := by
    rw [sourceGenericPointFirstEquiv_mk, sourceGenericPointGroupEquiv_galois, hδ]
    rfl
  have hconj : (AlgEquiv.autCongr eΩ δ).restrictScalars U.functionField =
      AlgEquiv.autCongr (sourceClosureFunctionFieldEquiv p hpoint eΩ) σ := by
    apply AlgEquiv.ext
    intro a
    rfl
  rw [← hn]
  change D ((A).symm (A (arithmeticFirstMk (πs).toMonoidHom.ker
    (fieldSourceAbsoluteGaloisHom F Ω₀ p δ)))) = _
  rw [(A).symm_apply_apply, sourceSuppliedCanonicalFirstEquiv_mk,
    sourceSuppliedCanonicalGroupEquiv_galois, hconj]
  rfl

variable {C : Scheme} [IsIntegral C] (j : U ⟶ C) [IsOpenImmersion j]

/-- The original closed first-cover points under the specified actual
native-to-supplied closure comparison. -/
def sourceClosureClosedPointEquiv :
    let _ : Algebra U.functionField Ω₀ := genericFieldSourceClosureAlgebra p Ω₀
    let _ : IsSepClosure U.functionField Ω₀ := genericFieldSourceClosure_isSepClosure p Ω₀
    FirstCoverClosedPoint j Ω₀ π₀ ≃ FirstCoverClosedPoint j Ω π := by
  intro nativeAlgebra nativeClosure
  let E := firstCoverClosureEquiv j (sourceClosureFunctionFieldEquiv p hpoint eΩ)
    π₀ π (Q).toMulEquiv (sourceClosureCanonicalFirstEquiv_galois p hpoint eΩ k κ f)
  have hbase := firstCoverClosureEquiv_base j (sourceClosureFunctionFieldEquiv p hpoint eΩ)
    π₀ π (Q).toMulEquiv (sourceClosureCanonicalFirstEquiv_galois p hpoint eΩ k κ f)
  refine
    { toFun := fun z => ⟨E z.val, (hbase z.val).symm ▸ z.property⟩
      invFun := fun z => ⟨E.symm z.val, ?_⟩
      left_inv := fun z => Subtype.ext (E.symm_apply_apply z.val)
      right_inv := fun z => Subtype.ext (E.apply_symm_apply z.val) }
  have h := hbase (E.symm z.val)
  rw [E.apply_symm_apply] at h
  exact h ▸ z.property

omit [IsIntegral C] [IsNormalIntegral U] in
/-- The same closure comparison preserves each literal original center. -/
theorem sourceClosureClosedPointEquiv_base :
    let _ : Algebra U.functionField Ω₀ := genericFieldSourceClosureAlgebra p Ω₀
    let _ : IsSepClosure U.functionField Ω₀ := genericFieldSourceClosure_isSepClosure p Ω₀
    ∀ z : FirstCoverClosedPoint j Ω₀ π₀,
    firstCoverNormalizationBase j Ω π (sourceClosureClosedPointEquiv p hpoint eΩ k κ f j z).val =
      firstCoverNormalizationBase j Ω₀ π₀ z.val := by
  intro nativeAlgebra nativeClosure z
  exact firstCoverClosureEquiv_base j (sourceClosureFunctionFieldEquiv p hpoint eΩ)
    π₀ π (Q).toMulEquiv (sourceClosureCanonicalFirstEquiv_galois p hpoint eΩ k κ f) z.val

omit [IsIntegral C] in
/-- The point equivalence retains the same full original first map. -/
theorem sourceClosureClosedPointEquiv_smul :
    let _ : Algebra U.functionField Ω₀ := genericFieldSourceClosureAlgebra p Ω₀
    let _ : IsSepClosure U.functionField Ω₀ := genericFieldSourceClosure_isSepClosure p Ω₀
    ∀ (g : ArithmeticFirstQuotient (π₀).toMonoidHom.ker)
      (z : FirstCoverClosedPoint j Ω₀ π₀),
    sourceClosureClosedPointEquiv p hpoint eΩ k κ f j (g • z) =
      Q g • sourceClosureClosedPointEquiv p hpoint eΩ k κ f j z := by
  intro nativeAlgebra nativeClosure g z
  apply Subtype.ext
  exact firstCoverClosureEquiv_smul j (sourceClosureFunctionFieldEquiv p hpoint eΩ)
    π₀ π (Q).toMulEquiv (sourceClosureCanonicalFirstEquiv_galois p hpoint eΩ k κ f) g z.val

end AnabelianGeometry.FiniteField

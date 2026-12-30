/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.RayClass.OriginalMarkedGeometricJacobian

/-! # The marked Abel–Jacobi diagram over the algebraic closure -/

public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open AlgebraicGeometry.GeneralizedJacobian AlgebraicGeometry.SmoothProperCurve
open AlgebraicCurve
open scoped CategoryTheory.MonObj

namespace EtaleFundamentalGroups.Tame

section PointPair

variable {k κ : Type u} [Field k] [Field κ] [Algebra k κ] [Algebra.IsAlgebraic k κ]

/-- Two geometric points on the same scheme have a common finite coefficient field. -/
theorem exists_finiteIntermediateField_point_pair {U : Scheme.{u}} (f : U ⟶ Spec (.of k))
    [LocallyOfFinitePresentation f]
    (P Q : Over.mk (Spec.algebraMap k κ) ⟶ Over.mk f) :
    ∃ (E : IntermediateField k κ) (_ : FiniteDimensional k E)
      (P' Q' : Over.mk (Spec.algebraMap k E) ⟶ Over.mk f),
        intermediateFieldPointMap E ≫ P' = P ∧ intermediateFieldPointMap E ≫ Q' = Q := by
  obtain ⟨E, hE, p, hp, hP⟩ := exists_finiteIntermediateField_point k κ f P.left (Over.w P)
  obtain ⟨F, hF, q, hq, hQ⟩ := exists_finiteIntermediateField_point k κ f Q.left (Over.w Q)
  let L := E ⊔ F
  let P' : Over.mk (Spec.algebraMap k E) ⟶ Over.mk f := Over.homMk p hp
  let Q' : Over.mk (Spec.algebraMap k F) ⟶ Over.mk f := Over.homMk q hq
  have hEP : intermediateFieldPointMap E ≫ P' = P := Over.OverMorphism.ext hP
  have hFQ : intermediateFieldPointMap F ≫ Q' = Q := Over.OverMorphism.ext hQ
  have hEL : E ≤ L := le_sup_left
  have hFL : F ≤ L := le_sup_right
  let _ : FiniteDimensional k E := hE
  let _ : FiniteDimensional k F := hF
  exact ⟨L, IntermediateField.finiteDimensional_sup E F, intermediateFieldPointInclusion hEL ≫ P',
    intermediateFieldPointInclusion hFL ≫ Q',
    (intermediateFieldPointMap_comp_inclusion_assoc hEL P').trans hEP,
    (intermediateFieldPointMap_comp_inclusion_assoc hFL Q').trans hFQ⟩

/-- A common finite field of definition can contain a prescribed finite intermediate field. -/
theorem exists_finiteIntermediateField_point_pair_above {U : Scheme.{u}} (f : U ⟶ Spec (.of k))
    [LocallyOfFinitePresentation f]
    (B : IntermediateField k κ) [FiniteDimensional k B]
    (P Q : Over.mk (Spec.algebraMap k κ) ⟶ Over.mk f) :
    ∃ (E : IntermediateField k κ) (_ : FiniteDimensional k E) (_ : B ≤ E)
      (P' Q' : Over.mk (Spec.algebraMap k E) ⟶ Over.mk f),
        intermediateFieldPointMap E ≫ P' = P ∧ intermediateFieldPointMap E ≫ Q' = Q := by
  obtain ⟨E, hE, P', Q', hP, hQ⟩ := exists_finiteIntermediateField_point_pair f P Q
  let _ : FiniteDimensional k E := hE
  let L := E ⊔ B
  have hEL : E ≤ L := le_sup_left
  exact ⟨L, IntermediateField.finiteDimensional_sup E B, le_sup_right,
    intermediateFieldPointInclusion hEL ≫ P', intermediateFieldPointInclusion hEL ≫ Q',
    (intermediateFieldPointMap_comp_inclusion_assoc hEL P').trans hP,
    (intermediateFieldPointMap_comp_inclusion_assoc hEL Q').trans hQ⟩

end PointPair

section NativePoint

variable {k E : Type u} [Field k] [Field E] [Algebra k E]
  [IsFiniteEtale (Spec.algebraMap k E)] {C U : Scheme.{u}}
  (c : C ⟶ Spec (.of k)) (j : U ⟶ C)

local notation "s" => Spec.algebraMap k E
local notation "cE" => constantBaseChangeCompactificationStructure k E c
local notation "jE" => constantBaseChangeOpen k E c j
local notation "ZE" => constantBaseChangeCompactification k E (j ≫ c)
local notation "PType" => {P : Spec (CommRingCat.of E) ⟶ ZE // P ≫ (jE ≫ cE) = 𝟙 _}

/-- View a point over the finite coefficient field as a rational point of the native cover. -/
def constantCoverRationalPointOfOriginal
    (P : Over.mk (Spec.algebraMap k E) ⟶ Over.mk (j ≫ c)) : PType := by
  have hw : (𝟙 (Spec (.of E))) ≫ s = P.left ≫ (j ≫ c) :=
    (Category.id_comp s).trans (Over.w P).symm
  exact ⟨pullback.lift (𝟙 _) P.left hw,
    (congrArg (pullback.lift (𝟙 _) P.left hw ≫ ·)
      (constantBaseChangeOpen_structure k E c j)).trans (pullback.lift_fst _ _ _)⟩

/-- The native point projects to the original point under the open-curve projection. -/
theorem constantCoverRationalPointOfOriginal_comp
    (P : Over.mk (Spec.algebraMap k E) ⟶ Over.mk (j ≫ c)) :
    (constantCoverRationalPointOfOriginal c j P).val ≫ pullback.snd s (j ≫ c) = P.left :=
  pullback.lift_snd _ _ _

variable [IsIntegral C] [IsIntegral U] [IsProper c] [SmoothOfRelativeDimension 1 c]
  [IsOpenImmersion j] {d : ℕ} (D : RelEffCartierDiv c d (𝟙 (Spec (.of k))))
  (hD : let _ : Algebra k U.functionField := (baseToFunctionField (j ≫ c)).toAlgebra
    (boundaryCurveModel c j).functionFieldModulus D = Inertia.openSourceBoundaryModulus c j)

attribute [local instance] Inertia.smoothOpenCurve
  AlgebraicGeometry.isDominant_fromSpecStalk_genericPoint

/-- The original Jacobian uses the same open point when viewed through the native cover. -/
theorem originalBoundaryPointOfConstantCover_ofOriginal
    (P : Over.mk (Spec.algebraMap k E) ⟶ Over.mk (j ≫ c)) :
    originalBoundaryPointOfConstantCover c j D hD (constantCoverRationalPointOfOriginal c j P) =
      P ≫ tameBoundaryComplementHom c j D hD := by
  let i := (modulusComplement (modulusCurveMap D)).ι
  let w := tameBoundaryComplementHom c j D hD
  apply Over.OverMorphism.ext
  apply (cancel_mono i).mp
  have h₁ := originalBoundaryPointOfConstantCover_comp c j D hD
    (constantCoverRationalPointOfOriginal c j P)
  have h₂ := (Category.assoc P.left w.left i).trans
    (congrArg (P.left ≫ ·) (tameBoundaryComplementHom_comp c j D hD))
  exact h₁.trans ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ j) (constantCoverRationalPointOfOriginal_comp c j P)).trans h₂.symm))

end NativePoint

section DescendedAbelValues

variable {k κ : Type u} [Field k] [Field κ] [Algebra k κ]
  {C₁ C₂ : Scheme.{u}}
  (c₁ : C₁ ⟶ Spec (.of k)) [IsProper c₁] [SmoothOfRelativeDimension 1 c₁]
  [GeometricallyIntegral c₁]
  (c₂ : C₂ ⟶ Spec (.of k)) [IsProper c₂] [SmoothOfRelativeDimension 1 c₂]
  [GeometricallyIntegral c₂]
  {d₁ d₂ : ℕ}
  (D₁ : RelEffCartierDiv c₁ d₁ (𝟙 (Spec (.of k))))
  (D₂ : RelEffCartierDiv c₂ d₂ (𝟙 (Spec (.of k))))

local notation "J₁" => CommGrp.X (groupScheme c₁ D₁)
local notation "J₂" => CommGrp.X (groupScheme c₂ D₂)
local notation "U₁" => Over.mk (Scheme.Opens.ι (modulusComplement (modulusCurveMap D₁)) ≫ c₁)
local notation "U₂" => Over.mk (Scheme.Opens.ι (modulusComplement (modulusCurveMap D₂)) ≫ c₂)

/-- The finite-stage marked point equation restricts to a geometric Abel equation
for the two points and their two images over that same coefficient field. -/
theorem modulusAbelDifferencePoint_geometric_of_stage
    (E : IntermediateField k κ)
    (ψE : (Over.mk (Spec.algebraMap k E) ⟶ J₁) → (Over.mk (Spec.algebraMap k E) ⟶ J₂))
    (ψ : (Over.mk (Spec.algebraMap k κ) ⟶ J₁) → (Over.mk (Spec.algebraMap k κ) ⟶ J₂))
    (hψ : ∀ P, ψ (intermediateFieldPointMap E ≫ P) = intermediateFieldPointMap E ≫ ψE P)
    (P Q : Over.mk (Spec.algebraMap k E) ⟶ U₁)
    (P' Q' : Over.mk (Spec.algebraMap k E) ⟶ U₂)
    (hE : ψE (modulusAbelDifferencePoint c₁ D₁ P Q) = modulusAbelDifferencePoint c₂ D₂ P' Q') :
    ψ (modulusAbelDifferencePoint c₁ D₁ (intermediateFieldPointMap E ≫ P)
        (intermediateFieldPointMap E ≫ Q)) =
      modulusAbelDifferencePoint c₂ D₂ (intermediateFieldPointMap E ≫ P')
        (intermediateFieldPointMap E ≫ Q') := by
  let a := intermediateFieldPointMap E
  exact (congrArg ψ (modulusAbelDifferencePoint_comp c₁ D₁ a P Q).symm).trans
    ((hψ (modulusAbelDifferencePoint c₁ D₁ P Q)).trans
      ((congrArg (a ≫ ·) hE).trans (modulusAbelDifferencePoint_comp c₂ D₂ a P' Q')))

end DescendedAbelValues
open ProCGroups.Abelian ProCGroups.Abelian.MixedAbelianProSigma

attribute [local instance] originalJacobianNativeSmooth originalJacobianNativeGeometricallyIntegral
  Inertia.smoothOpenCurve AlgebraicGeometry.isDominant_fromSpecStalk_genericPoint

attribute [local instance] constantCoverTameGeometricKernel_compactSpace
  GeometricallyIrreducible.geometricallyConnected

variable (k κ : Type u) [Field k] [Finite k] [Field κ] [Algebra k κ]
  [IsAlgClosure k κ] [IsSepClosure k κ] [IsSepClosed κ]
  {X₁ U₁ X₂ U₂ : Scheme.{u}}
  [IsIntegral X₁] [IsNormalIntegral X₁] [IsIntegral U₁] [IsNormalIntegral U₁]
  [IsLocallyNoetherian U₁]
  [IsIntegral X₂] [IsNormalIntegral X₂] [IsIntegral U₂] [IsNormalIntegral U₂]
  [IsLocallyNoetherian U₂]
  (c₁ : X₁ ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 c₁] [IsProper c₁]
  [GeometricallyIntegral c₁]
  (c₂ : X₂ ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 c₂] [IsProper c₂]
  [GeometricallyIntegral c₂]
  (j₁ : U₁ ⟶ X₁) [IsOpenImmersion j₁] [GeometricallyConnected (j₁ ≫ c₁)]
  (j₂ : U₂ ⟶ X₂) [IsOpenImmersion j₂] [GeometricallyConnected (j₂ ≫ c₂)]
  (Ω₁ Ω₂ : Type u) [Field Ω₁] [Field Ω₂]
  [Algebra U₁.functionField Ω₁] [IsSepClosure U₁.functionField Ω₁] [IsSepClosed Ω₁]
  [Algebra U₂.functionField Ω₂] [IsSepClosure U₂.functionField Ω₂] [IsSepClosed Ω₂]

variable (sigma : Set ℕ)

variable
  (Φ : ArithmeticQuotient sigma
      (tameArithmeticProjection k κ c₁ j₁ (Scheme.genericExtensionMorphism U₁ Ω₁)).toMonoidHom.ker
    ≃ₜ* ArithmeticQuotient sigma
      (tameArithmeticProjection k κ c₂ j₂ (Scheme.genericExtensionMorphism U₂ Ω₂)).toMonoidHom.ker)

variable
  (hΦ :
    let t₁ := tameArithmeticProjection k κ c₁ j₁ (Scheme.genericExtensionMorphism U₁ Ω₁)
    let t₂ := tameArithmeticProjection k κ c₂ j₂ (Scheme.genericExtensionMorphism U₂ Ω₂)
    let Q₁ := ArithmeticQuotient sigma t₁.toMonoidHom.ker
    let Q₂ := ArithmeticQuotient sigma t₂.toMonoidHom.ker
    let p₁ : Q₁ →ₜ* Gal(κ/k) := MixedAbelianProSigma.arithmeticProjection sigma t₁
    let p₂ : Q₂ →ₜ* Gal(κ/k) := MixedAbelianProSigma.arithmeticProjection sigma t₂
    let e : Q₁ ≃* Q₂ := ContinuousMulEquiv.toMulEquiv Φ
    ∀ z : Q₁, p₂.toMonoidHom.toFun (e.toFun z) = p₁.toMonoidHom.toFun z)

variable
  {d₁ d₂ : ℕ}
  (D₁ : RelEffCartierDiv c₁ d₁ (𝟙 (Spec (.of k))))
  (D₂ : RelEffCartierDiv c₂ d₂ (𝟙 (Spec (.of k))))
  (hD₁ : let _ : Algebra k U₁.functionField := (baseToFunctionField (j₁ ≫ c₁)).toAlgebra
      (boundaryCurveModel c₁ j₁).functionFieldModulus D₁ = Inertia.openSourceBoundaryModulus c₁ j₁)
  (hD₂ : let _ : Algebra k U₂.functionField := (baseToFunctionField (j₂ ≫ c₂)).toAlgebra
      (boundaryCurveModel c₂ j₂).functionFieldModulus D₂ = Inertia.openSourceBoundaryModulus c₂ j₂)

local notation "J1" => CommGrp.X (groupScheme c₁ D₁)
local notation "J2" => CommGrp.X (groupScheme c₂ D₂)


local notation "Uover₁" => Over.mk (j₁ ≫ c₁)
local notation "Uover₂" => Over.mk (j₂ ≫ c₂)
local notation "Sκ" => Over.mk (Spec.algebraMap k κ)

section FiniteCorrespondence

variable (E : IntermediateField k κ) [FiniteDimensional k E]
local notation "cE₁" => constantBaseChangeCompactificationStructure k E c₁
local notation "cE₂" => constantBaseChangeCompactificationStructure k E c₂
local notation "jE₁" => constantBaseChangeOpen k E c₁ j₁
local notation "jE₂" => constantBaseChangeOpen k E c₂ j₂
local notation "ZE₁" => constantBaseChangeCompactification k E (j₁ ≫ c₁)
local notation "ZE₂" => constantBaseChangeCompactification k E (j₂ ≫ c₂)
local notation "KE₁" => Scheme.functionField ZE₁
local notation "KE₂" => Scheme.functionField ZE₂

/-- The marked point correspondence over the algebraic closure restricts to
the Frobenius correspondence on the original open curves over each coefficient field. -/
@[expose]
def originalMarkedPointCorrespondenceAtStage (u : (Sκ ⟶ Uover₁) ≃ (Sκ ⟶ Uover₂)) : Prop :=
    let _ : Finite E := Module.finite_of_finite k
    let _ : IsAlgClosure E κ :=
      ⟨IsAlgClosure.isAlgClosed k, Algebra.IsAlgebraic.tower_top (K := k) E⟩
    let _ : IsSepClosure E κ :=
      ⟨IsSepClosure.sep_closed k, Algebra.isSeparable_tower_top_of_isSeparable k E κ⟩
    let _ : IsFiniteEtale (Spec.algebraMap k E) := constantField_specMap_isFiniteEtale k E
    let P₁ := {P : Spec (.of E) ⟶ ZE₁ // P ≫ (jE₁ ≫ cE₁) = 𝟙 _}
    let P₂ := {P : Spec (.of E) ⟶ ZE₂ // P ≫ (jE₂ ≫ cE₂) = 𝟙 _}
    let _ : Algebra E KE₁ := (baseToFunctionField (jE₁ ≫ cE₁)).toAlgebra
    let _ : Algebra E KE₂ := (baseToFunctionField (jE₂ ≫ cE₂)).toAlgebra
    let p₁ := jacobianBoundaryStageFieldAlgebra k E c₁ j₁
    let p₂ := jacobianBoundaryStageFieldAlgebra k E c₂ j₂
    let _ : Algebra (RatFunc E) KE₁ := p₁.val
    let _ : Algebra (RatFunc E) KE₂ := p₂.val
    let _ : IsScalarTower E (RatFunc E) KE₁ := p₁.property.1
    let _ : IsScalarTower E (RatFunc E) KE₂ := p₂.property.1
    let _ : FunctionField E KE₁ := p₁.property.2.1
    let _ : FunctionField E KE₂ := p₂.property.2.1
    let _ : HasPrincipalDivisors E KE₁ := jacobianBoundaryStagePrincipalDivisors k E c₁ j₁
    let _ : HasPrincipalDivisors E KE₂ := jacobianBoundaryStagePrincipalDivisors k E c₂ j₂
    ∃ v : P₁ ≃ P₂,
      (∀ P, rationalPointRayFrobenius cE₂ jE₂ (v P) =
        constantCoverRayEquivOfMarked k κ E c₁ c₂ j₁ j₂ Ω₁ Ω₂ sigma Φ hΦ
          (rationalPointRayFrobenius cE₁ jE₁ P)) ∧
      ∀ P : Over.mk (Spec.algebraMap k E) ⟶ Uover₁,
        u (intermediateFieldPointMap E ≫ P) ≫ tameBoundaryComplementHom c₂ j₂ D₂ hD₂ =
          intermediateFieldPointMap E ≫ originalBoundaryPointOfConstantCover c₂ j₂ D₂ hD₂
            (v (constantCoverRationalPointOfOriginal c₁ j₁ P))

end FiniteCorrespondence

/-- The Abel–Jacobi diagram follows from the finite Frobenius correspondences
over fields containing a single finite field of definition. -/
theorem existsUnique_originalMarkedGeometricJacobianEquiv_abel_of_cofinal
    (B : IntermediateField k κ) [FiniteDimensional k B]
    (u : (Sκ ⟶ Uover₁) ≃ (Sκ ⟶ Uover₂))
    (hu : ∀ (E : IntermediateField k κ) (hE : FiniteDimensional k E), B ≤ E →
      let _ : FiniteDimensional k E := hE
      originalMarkedPointCorrespondenceAtStage k κ c₁ c₂ j₁ j₂ Ω₁ Ω₂ sigma Φ hΦ D₂ hD₂ E u) :
    ∃! ψ : (Sκ ⟶ J1) ≃* (Sκ ⟶ J2),
      (∀ (E : IntermediateField k κ) (hE : FiniteDimensional k E)
        (P : Over.mk (Spec.algebraMap k E) ⟶ J1),
      ψ (intermediateFieldPointMap E ≫ P) = intermediateFieldPointMap E ≫
        (let _ : FiniteDimensional k E := hE
         originalMarkedJacobianEquiv_atStage
           k κ c₁ c₂ j₁ j₂ Ω₁ Ω₂ sigma Φ hΦ D₁ D₂ hD₁ hD₂ E P)) ∧
      ∀ P Q : Sκ ⟶ Uover₁,
      ψ (modulusAbelDifferencePoint c₁ D₁ (P ≫ tameBoundaryComplementHom c₁ j₁ D₁ hD₁)
          (Q ≫ tameBoundaryComplementHom c₁ j₁ D₁ hD₁)) =
        modulusAbelDifferencePoint c₂ D₂ (u P ≫ tameBoundaryComplementHom c₂ j₂ D₂ hD₂)
          (u Q ≫ tameBoundaryComplementHom c₂ j₂ D₂ hD₂) := by
  obtain ⟨ψ, hψ, huniq⟩ := existsUnique_originalMarkedGeometricJacobianEquiv
      k κ c₁ c₂ j₁ j₂ Ω₁ Ω₂ sigma Φ hΦ D₁ D₂ hD₁ hD₂
  refine ⟨ψ, ⟨hψ, ?_⟩, fun ψ' h => huniq ψ' h.1⟩
  intro P Q
  obtain ⟨E, hE, hBE, P', Q', hP, hQ⟩ :=
    exists_finiteIntermediateField_point_pair_above (j₁ ≫ c₁) B P Q
  let _ : FiniteDimensional k E := hE
  have : IsFiniteEtale (Spec.algebraMap k E) := constantField_specMap_isFiniteEtale k E
  have h := hu E hE hBE
  unfold originalMarkedPointCorrespondenceAtStage at h
  obtain ⟨v, hv, hvcomp⟩ := h
  let a := intermediateFieldPointMap E
  let p := constantCoverRationalPointOfOriginal c₁ j₁ P'
  let q := constantCoverRationalPointOfOriginal c₁ j₁ Q'
  let copen₁ := tameBoundaryComplementHom c₁ j₁ D₁ hD₁
  let copen₂ := tameBoundaryComplementHom c₂ j₂ D₂ hD₂
  let y₁ := originalBoundaryPointOfConstantCover (E := E) c₁ j₁ D₁ hD₁
  let y₂ := originalBoundaryPointOfConstantCover (E := E) c₂ j₂ D₂ hD₂
  have h₁ (x : Over.mk (Spec.algebraMap k E) ⟶ Uover₁) :
      a ≫ y₁ (constantCoverRationalPointOfOriginal c₁ j₁ x) = (a ≫ x) ≫ copen₁ :=
    (congrArg (a ≫ ·) (originalBoundaryPointOfConstantCover_ofOriginal c₁ j₁ D₁ hD₁ x)).trans
      (Category.assoc _ _ _).symm
  have hP₁ : a ≫ y₁ p = P ≫ copen₁ := (h₁ P').trans (congrArg (· ≫ copen₁) hP)
  have hQ₁ : a ≫ y₁ q = Q ≫ copen₁ := (h₁ Q').trans (congrArg (· ≫ copen₁) hQ)
  have hP₂ : a ≫ y₂ (v p) = u P ≫ copen₂ :=
    (hvcomp P').symm.trans (congrArg (fun x => u x ≫ copen₂) hP)
  have hQ₂ : a ≫ y₂ (v q) = u Q ≫ copen₂ :=
    (hvcomp Q').symm.trans (congrArg (fun x => u x ≫ copen₂) hQ)
  let ψE := originalMarkedJacobianEquiv_atStage
    k κ c₁ c₂ j₁ j₂ Ω₁ Ω₂ sigma Φ hΦ D₁ D₂ hD₁ hD₂ E
  have hfinite := originalMarkedJacobianEquiv_atStage_abel k κ c₁ c₂ j₁ j₂ Ω₁ Ω₂ sigma Φ hΦ
    D₁ D₂ hD₁ hD₂ E v hv p q
  have hd := modulusAbelDifferencePoint_geometric_of_stage c₁ c₂ D₁ D₂ E ψE ψ (hψ E hE)
    (y₁ p) (y₁ q) (y₂ (v p)) (y₂ (v q)) hfinite
  exact (congrArg ψ (congrArg₂ (modulusAbelDifferencePoint c₁ D₁) hP₁.symm hQ₁.symm)).trans
    (hd.trans (congrArg₂ (modulusAbelDifferencePoint c₂ D₂) hP₂ hQ₂))

/-- A point correspondence with the prescribed finite Frobenius restrictions
gives the Abel–Jacobi diagram for the actual marked Jacobian isomorphism. -/
theorem existsUnique_originalMarkedGeometricJacobianEquiv_abel
    (u : (Sκ ⟶ Uover₁) ≃ (Sκ ⟶ Uover₂))
    (hu : ∀ (E : IntermediateField k κ) (hE : FiniteDimensional k E),
      let _ : FiniteDimensional k E := hE
      originalMarkedPointCorrespondenceAtStage k κ c₁ c₂ j₁ j₂ Ω₁ Ω₂ sigma Φ hΦ D₂ hD₂ E u) :
    ∃! ψ : (Sκ ⟶ J1) ≃* (Sκ ⟶ J2),
      (∀ (E : IntermediateField k κ) (hE : FiniteDimensional k E)
        (P : Over.mk (Spec.algebraMap k E) ⟶ J1),
      ψ (intermediateFieldPointMap E ≫ P) = intermediateFieldPointMap E ≫
        (let _ : FiniteDimensional k E := hE
         originalMarkedJacobianEquiv_atStage
           k κ c₁ c₂ j₁ j₂ Ω₁ Ω₂ sigma Φ hΦ D₁ D₂ hD₁ hD₂ E P)) ∧
      ∀ P Q : Sκ ⟶ Uover₁,
      ψ (modulusAbelDifferencePoint c₁ D₁ (P ≫ tameBoundaryComplementHom c₁ j₁ D₁ hD₁)
          (Q ≫ tameBoundaryComplementHom c₁ j₁ D₁ hD₁)) =
        modulusAbelDifferencePoint c₂ D₂ (u P ≫ tameBoundaryComplementHom c₂ j₂ D₂ hD₂)
          (u Q ≫ tameBoundaryComplementHom c₂ j₂ D₂ hD₂) :=
  existsUnique_originalMarkedGeometricJacobianEquiv_abel_of_cofinal
    k κ c₁ c₂ j₁ j₂ Ω₁ Ω₂ sigma Φ hΦ D₁ D₂ hD₁ hD₂ (⊥ : IntermediateField k κ) u
    (fun E hE _ => hu E hE)

end EtaleFundamentalGroups.Tame

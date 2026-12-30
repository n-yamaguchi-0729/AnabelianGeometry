/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.ConstantCovers.ConstantCoverInteriorAbelianDetection
public import Nyll.AnabelianGeometry.FiniteField.ConstantCovers.ConstantStageAbelianDetection
public import Nyll.AnabelianGeometry.FiniteField.ConstantCovers.ConstantStageMarkedCoordinates
public import Nyll.AnabelianGeometry.FiniteField.ConstantCovers.PreimageGeometricConjugacy
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.SuppliedFirstAbelianDetection
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.Fields.FiniteConstantsInClosure
public import Nyll.EtaleFundamentalGroups.GeometricFiber.ArithmeticSurjective
public import Nyll.EtaleFundamentalGroups.GeometricFiber.ConstantFieldInclusionFiberPoint
public import Nyll.ProCGroups.Topologies.ContinuousMonoidHom

/-! # Geometric conjugacy of interior decomposition groups detects the full first map -/

public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open EtaleFundamentalGroups EtaleFundamentalGroups.Inertia ProCGroups.Abelian FunctionField

namespace AnabelianGeometry.FiniteField

open ArithmeticSection

attribute [local instance] arithmeticOpenSubgroup_topologicalGroup

variable (k κ Ω : Type) [Field k] [Finite k] [Field κ] [Field Ω]
  [Algebra k κ] [IsSepClosure k κ] [IsSepClosed κ] [IsAlgClosed κ]
  {X U V : Scheme} [IsIntegral X] [IsNormalIntegral X] [IsIntegral U] [IsNormalIntegral U]
  [Algebra U.functionField Ω] [IsSepClosure U.functionField Ω] [IsSepClosed Ω]
  (c : X ⟶ Spec (.of k)) [IsProper c] [SmoothOfRelativeDimension 1 c]
  [GeometricallyConnected c] (j : U ⟶ X) [IsOpenImmersion j] [GeometricallyConnected (j ≫ c)]
  (d : V ⟶ Spec (.of k)) {Λ : Type} [Field Λ] [IsSepClosed Λ] (y : Spec (.of Λ) ⟶ V)

local notation "π" => arithmeticFundamentalGroupHom k κ (j ≫ c) (U.genericExtensionMorphism Ω)
local notation "π'" => arithmeticFundamentalGroupHom k κ d y
local notation "P" => ArithmeticFirstQuotient (MonoidHom.ker (ContinuousMonoidHom.toMonoidHom π))
local notation "Q" => ArithmeticFirstQuotient (MonoidHom.ker (ContinuousMonoidHom.toMonoidHom π'))

/-- Two marked first maps that carry each interior decomposition group to
geometrically conjugate subgroups agree on the full geometric abelianization.
A single geometric conjugator compares them on the entire arithmetic first group. -/
theorem markedFirst_geometric_eq_and_inner_of_interior_conjugacy
    (e f : P ≃ₜ* Q)
    (he : ∀ g, arithmeticFirstProjection π' (e g) = arithmeticFirstProjection π g)
    (hf : ∀ g, arithmeticFirstProjection π' (f g) = arithmeticFirstProjection π g)
    (hconj : ∀ x : FirstCoverNormalizationPoint j Ω π,
      IsClosed ({firstCoverNormalizationBase j Ω π x} : Set X) →
      firstCoverNormalizationBase j Ω π x ∈ Set.range j →
      ∃ b : (arithmeticFirstProjection π').toMonoidHom.ker,
        ((MulAction.stabilizer P x).map e.toMonoidHom).map (MulAut.conj b.val).toMonoidHom =
          (MulAction.stabilizer P x).map f.toMonoidHom) :
    (∀ a : (arithmeticFirstProjection π).toMonoidHom.ker, e a.val = f a.val) ∧
      ∃ b : (arithmeticFirstProjection π').toMonoidHom.ker,
        ∀ x : P, f x = b.val⁻¹ * e x * b.val := by
  have : T1Space Gal(κ/k) := @T2Space.t1Space _ (krullTopology k κ)
    (krullTopology_t2 (K := k) (L := κ))
  have : CompactSpace (π).toMonoidHom.ker :=
    ProCGroups.ContinuousMonoidHom.compactSpace_ker π
  have : CompactSpace (π').toMonoidHom.ker :=
    ProCGroups.ContinuousMonoidHom.compactSpace_ker π'
  have hπ := arithmeticFundamentalGroupHom_surjective k κ (j ≫ c) (U.genericExtensionMorphism Ω)
  apply markedFirst_geometric_eq_and_inner_of_cofinalConstantAbelianizations
    k κ π π' hπ e f he hf (fun n : ℕ+ => n) (fun n => ⟨n, dvd_refl _⟩)
  · intro n
    let E := (finiteConstantsInClosure k κ (n : ℕ)).toIntermediateField
    have : FiniteDimensional k E := (finiteConstantsInClosure k κ (n : ℕ)).finiteDimensional
    have : Finite E := finite_finiteConstantsInClosure k κ (n : ℕ)
    have : IsSepClosure E κ := constantStageConstants_isSepClosure k κ (n : ℕ)
    have : IsFiniteEtale (Spec.map (CommRingCat.ofHom (algebraMap k E))) :=
      constantField_specMap_isFiniteEtale k E
    let G := (constantDegreeOpenNormal k κ (n : ℕ)).toOpenSubgroup
    apply originalCoverAbelian_eq_of_arithmeticPreimage_eq π π' e f he hf
    exact constantCover_abelianEquiv_eq_of_geometric_interior_conjugacy k κ Ω c j E G rfl
      (constantDegreeGaloisEquiv k κ (n : ℕ)) (constantDegreeGaloisEquiv_apply k κ (n : ℕ))
      (arithmeticFirstProjection π') e f he hf hconj
  · apply suppliedFirst_abelianEquiv_eq_of_interior_decomposition k κ Ω c j
      (arithmeticFirstProjection π') e f he hf
    intro x hx hi
    obtain ⟨b, hb⟩ := hconj x hx hi
    exact ⟨b.val, hb⟩

end AnabelianGeometry.FiniteField

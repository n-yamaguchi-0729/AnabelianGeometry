/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.ConstantCovers.CanonicalConstantCoverQuotients
public import Nyll.AnabelianGeometry.FiniteField.ConstantCovers.ConstantCoverInteriorSections
public import Nyll.AnabelianGeometry.FiniteField.ConstantCovers.MarkedConstantCoverDecompositionDescent
public import Nyll.AnabelianGeometry.FiniteField.ConstantCovers.PreimageGeometricConjugacy
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.SuppliedFirstAbelianDetection
public import Nyll.EtaleFundamentalGroups.GaloisCovers.ConstantBaseChangeCompactification

/-! # Abelian detection at a finite constant stage from original interior decomposition groups -/

public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open EtaleFundamentalGroups EtaleFundamentalGroups.Inertia ProCGroups.Abelian

namespace AnabelianGeometry.FiniteField

open ArithmeticSection

attribute [local instance] arithmeticOpenSubgroup_topologicalGroup

section Structure

variable (k κ Ω : Type) [Field k] [Finite k] [Field κ] [Field Ω]
  [Algebra k κ] [IsSepClosure k κ] [IsAlgClosed κ]
  {X U : Scheme} [IsIntegral X] [IsIntegral U] [IsNormalIntegral U]
  [Algebra U.functionField Ω] [IsSepClosure U.functionField Ω] [IsSepClosed Ω]
  (c : X ⟶ Spec (.of k)) [IsProper c] [SmoothOfRelativeDimension 1 c]
  (j : U ⟶ X) [IsOpenImmersion j] (d : U ⟶ Spec (.of k)) (hd : j ≫ c = d)

local notation "π" => arithmeticFundamentalGroupHom k κ d (U.genericExtensionMorphism Ω)
local notation "P" => ArithmeticFirstQuotient (MonoidHom.ker (ContinuousMonoidHom.toMonoidHom π))

include hd in
private theorem suppliedFirst_abelianEquiv_eq_of_structure_eq
    {Q : Type*} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
    (ρ : Q →ₜ* Gal(κ/k)) (e f : P ≃ₜ* Q)
    (he : ∀ g, ρ (e g) = arithmeticFirstProjection π g)
    (hf : ∀ g, ρ (f g) = arithmeticFirstProjection π g)
    (hconj : ∀ x : FirstCoverNormalizationPoint j Ω π,
      IsClosed ({firstCoverNormalizationBase j Ω π x} : Set X) →
      firstCoverNormalizationBase j Ω π x ∈ Set.range j →
      ∃ b : Q, ((MulAction.stabilizer P x).map e.toMonoidHom).map (MulAut.conj b).toMonoidHom =
        (MulAction.stabilizer P x).map f.toMonoidHom) :
    TopologicalAbelianization.congr e = TopologicalAbelianization.congr f := by
  subst d
  exact suppliedFirst_abelianEquiv_eq_of_interior_decomposition k κ Ω c j ρ e f he hf hconj

end Structure

variable (k κ Ω : Type) [Field k] [Finite k] [Field κ] [Field Ω]
  [Algebra k κ] [IsSepClosure k κ] [IsSepClosed κ] [IsAlgClosed κ]
  {X U : Scheme} [IsIntegral X] [IsNormalIntegral X] [IsIntegral U] [IsNormalIntegral U]
  [Algebra U.functionField Ω] [IsSepClosure U.functionField Ω] [IsSepClosed Ω]
  (c : X ⟶ Spec (.of k)) [IsProper c] [SmoothOfRelativeDimension 1 c]
  [GeometricallyConnected c] (j : U ⟶ X) [IsOpenImmersion j] [GeometricallyConnected (j ≫ c)]
  (E : IntermediateField k κ) [Finite E] [IsSepClosure E κ]
  [IsFiniteEtale (Spec.map (CommRingCat.ofHom (algebraMap k E)))]
  (G : OpenSubgroup Gal(κ/k)) (hfix : E.fixingSubgroup = G.toSubgroup)
  (a : G ≃ₜ* Gal(κ/E)) (ha : ∀ (σ : G) (x : κ), a σ x = (σ : Gal(κ/k)) x)

local notation "π" => arithmeticFundamentalGroupHom k κ (j ≫ c) (U.genericExtensionMorphism Ω)
local notation "P" => ArithmeticFirstQuotient (MonoidHom.ker (ContinuousMonoidHom.toMonoidHom π))

include hfix ha in
/-- Geometric conjugacy of every closed interior decomposition image on the
original first quotient detects the abelianized restriction to the whole
constant cover, including its characteristic-primary part. -/
theorem constantCover_abelianEquiv_eq_of_geometric_interior_conjugacy
    {Q : Type*} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
    (ρ : Q →ₜ* Gal(κ/k)) (e f : P ≃ₜ* Q)
    (he : ∀ g, ρ (e g) = arithmeticFirstProjection π g)
    (hf : ∀ g, ρ (f g) = arithmeticFirstProjection π g)
    (hconj : ∀ x : FirstCoverNormalizationPoint j Ω π,
      IsClosed ({firstCoverNormalizationBase j Ω π x} : Set X) →
      firstCoverNormalizationBase j Ω π x ∈ Set.range j →
      ∃ b : ρ.toMonoidHom.ker,
        ((MulAction.stabilizer P x).map e.toMonoidHom).map (MulAut.conj b.val).toMonoidHom =
          (MulAction.stabilizer P x).map f.toMonoidHom) :
    TopologicalAbelianization.congr (arithmeticPreimageEquiv e he G) =
      TopologicalAbelianization.congr (arithmeticPreimageEquiv f hf G) := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian c
  have : IsLocallyNoetherian U := isLocallyNoetherian_of_isOpenImmersion j
  let W := (pullback (j ≫ c)).obj (originalConstantFieldCover k E)
  have : CategoryTheory.PreGaloisCategory.IsConnected W := constantCover_isConnected k E (j ≫ c)
  have : IsIntegral W.left := isIntegral_left_of_isConnected_finiteEtale W
  have : IsNormalIntegral W.left := isNormalIntegral_left_of_isConnected_finiteEtale W
  let : Algebra U.functionField W.left.functionField := finiteEtaleFunctionFieldAlgebra W
  let := constantCoverGenericFieldAlgebra k κ Ω (j ≫ c) E
  have := constantCover_genericField_isScalarTower k κ Ω (j ≫ c) E
  have := constantCover_isSepClosure k κ Ω (j ≫ c) E
  let cE := constantBaseChangeCompactificationStructure k E c
  let jE := constantBaseChangeOpen k E c j
  let d := Limits.pullback.fst (originalConstantFieldCover k E).hom (j ≫ c)
  have : SmoothOfRelativeDimension 1 cE := inferInstanceAs
    (SmoothOfRelativeDimension 1 (Limits.pullback.fst (originalConstantFieldCover k E).hom c))
  let φ := constantCoverGenericFirstQuotientEquiv k κ Ω (j ≫ c) E G hfix a ha
  have hφ := constantCoverGenericFirstQuotientEquiv_arithmetic k κ Ω (j ≫ c) E G hfix a ha
  let eE := φ.trans (arithmeticPreimageEquiv e he G)
  let fE := φ.trans (arithmeticPreimageEquiv f hf G)
  let ρE := reparametrizedArithmetic ρ G a
  have h : TopologicalAbelianization.congr eE = TopologicalAbelianization.congr fE := by
    apply suppliedFirst_abelianEquiv_eq_of_structure_eq E κ Ω cE jE d
      (constantBaseChangeOpen_structure k E c j) ρE eE fE
      (fun g => (arithmeticPreimageEquiv_reparametrizedArithmetic e he G a (φ g)).trans (hφ g))
      (fun g => (arithmeticPreimageEquiv_reparametrizedArithmetic f hf G a (φ g)).trans (hφ g))
    intro z hz hi
    let A := constantCoverFirstNormalizationPointEquiv k κ Ω c j E G hfix a ha
    obtain ⟨x, rfl⟩ := A.surjective z
    have hx := (constantCoverFirstNormalizationPointEquiv_closed_interior_iff
      k κ Ω c j E G hfix a ha x).mpr ⟨hz, hi⟩
    obtain ⟨b, hb⟩ := hconj x hx.1 hx.2
    exact arithmeticPreimageEquiv_conjugate_of_intersection e f he hf G φ
      (MulAction.stabilizer P x) _ (constantCoverFirstNormalizationPointEquiv_stabilizer_image
        k κ Ω c j E G hfix a ha x) b hb
  exact abelianized_equiv_eq_of_trans φ
    (arithmeticPreimageEquiv e he G) (arithmeticPreimageEquiv f hf G) h

end AnabelianGeometry.FiniteField

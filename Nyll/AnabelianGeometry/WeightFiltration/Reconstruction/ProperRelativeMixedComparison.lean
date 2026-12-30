/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.ProperMixedSpecializationAtClosed
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.ProperMixedComparison
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.UnmarkedClosedProjection
public import Nyll.EtaleFundamentalGroups.GeometricFiber.ProperAbelianSpecializationKernel

/-! # Mixed and abelian specialization on a given unmarked chart -/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.PreGaloisCategory
open AlgebraicGeometry AlgebraicGeometry.FiniteEtale EtaleFundamentalGroups IsLocalRing
open ProCGroups ProCGroups.Abelian ProCGroups.ProC ProCGroups.Abelian.MixedAbelianProSigma

namespace AnabelianGeometry.WeightFiltration

universe u

/-- Relative proper specialization along a prescribed geometric generic
chart and path. The target may be any presentation of the group of the
closed fibre, in particular the tame projection for the empty boundary. -/
theorem properComplete_relativeMixedComparison
    (R K L : Type u) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [HenselianLocalRing R] [IsAdicComplete (maximalIdeal R) R]
    [IsSepClosed (ResidueField R)]
    [Field K] [Field L] [IsSepClosed L] [Algebra R K] [IsFractionRing R K]
    [Algebra K L] [Algebra R L] [IsScalarTower R K L]
    (p : ℕ) [Fact p.Prime] [CharP (ResidueField R) p]
    {C W : Scheme.{u}} [IsIntegral C] [IsNormalIntegral C] [ConnectedSpace W]
    (f : C ⟶ Spec (.of R)) [IsProper f] [Smooth f] [GeometricallyConnected f]
    (J : W ≅ pullback (Spec.algebraMap R L) f)
    (a : W ⟶ C) (ha : a = J.hom ≫ pullback.snd (Spec.algebraMap R L) f)
    {Ω Λ : Type u} [Field Ω] [IsSepClosed Ω] [Field Λ] [IsSepClosed Λ]
    (x : Spec (.of Ω) ⟶ W)
    (w : Spec (.of Λ) ⟶ pullback (Spec.map (CommRingCat.ofHom (residue R))) f)
    (y : Spec (.of Λ) ⟶ C) (t : fiber (x ≫ a) ≅ fiber y)
    {G : Type (u + 1)} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    (E : π₁ᵉᵗ(y) ≃ₜ* G) (sigma : Set ℕ) (hp : p ∉ sigma) :
    let α := (ContinuousMonoidHom.ofClass (continuousConjAut t)).comp
      (fundamentalGroupHom a x)
    let g := (ContinuousMonoidHom.ofClass E).comp α
    let sp := MixedAbelianProSigma.map sigma g
    let m := TopologicalAbelianization.map g
    Function.Surjective sp ∧ FiniteSpecializationFactorCriterion sp ∧
      Function.Surjective m ∧ HasOpenNormalBasisInClass (FiniteGroupClass.pGroup p) m.ker ∧
      m.ker ≤ proCResidualCore (FiniteGroupClass.sigmaGroup ({p}ᶜ : Set ℕ))
        (TopologicalAbelianization (π₁ᵉᵗ(x))) := by
  intro α g sp m
  let η := Spec.algebraMap R L
  let s := Spec.map (CommRingCat.ofHom (residue R))
  let ι := RingHom.id (ResidueField R)
  have hs : s = Spec.map (CommRingCat.ofHom ι) ≫ s := by
    simp only [ι, CommRingCat.ofHom_id, Spec.map_id, Category.id_comp]
  let A := J ≪≫ pullbackSymmetry η f
  let b := pullback.fst f η
  have hA : a = A.hom ≫ b := by
    change a = (J.hom ≫ (pullbackSymmetry η f).hom) ≫ pullback.fst f η
    rw [Category.assoc, pullbackSymmetry_hom_comp_fst]
    exact ha
  let x' := x ≫ A.hom
  let t' := relativePathOfSourceIso A a b hA x y t
  let e := namedModelPointedGroupEquiv A x x' rfl
  let z := w ≫ (pullbackSymmetry s f).hom
  let t₀ := (nonempty_fiber_iso (x' ≫ b) (z ≫ pullback.fst f s)).some
  let S := properCompleteGeometricSpecializationHom R f s ι hs η x' z t₀
  let B := fundamentalGroupEquivProperCompleteGeometricClosedFiber R f s ι hs z
  let d := ((B.trans (continuousConjAut t₀).symm).trans (continuousConjAut t')).trans E
  have h (v : π₁ᵉᵗ(x')) : g (e.symm v) = d (S v) := by
    have hRel : continuousConjAut t' (fundamentalGroupHom b x' (e (e.symm v))) =
        α (e.symm v) :=
      DFunLike.congr_fun (relativeHom_comp_sourceIso A a b hA x y t) (e.symm v)
    have hTri : B (S v) = continuousConjAut t₀ (fundamentalGroupHom b x' v) :=
      properCompleteGeometricSpecializationHom_triangle R f s ι hs η x' z t₀ v
    change E (α (e.symm v)) = E (continuousConjAut t' ((continuousConjAut t₀).symm (B (S v))))
    rw [← hRel, e.apply_symm_apply, hTri, ContinuousMulEquiv.symm_apply_apply]
  exact mixedAndAbelianSpecialization_of_comparisonSquare p sigma S g e.symm d h
    (properCompleteGeometricSpecializationHom_surjective R f s ι hs η x' z t₀)
    (properComplete_geometricSpecialization_mixed_finiteCriterion R K L p f s ι hs x' z t₀
      sigma (Or.inr hp))
    (fun q _ hq => (properComplete_geometricSpecialization_abelianProP_bijective
      R K L f p s ι hs x' z t₀ q hq).injective)

end AnabelianGeometry.WeightFiltration

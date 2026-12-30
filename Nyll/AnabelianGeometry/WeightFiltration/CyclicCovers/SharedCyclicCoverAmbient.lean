module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AnabelianGeometry.WeightFiltration.CyclicCovers.SharedCyclicCoverChartPoint
public import Nyll.SchemeTheory.FunctionFields.GenericFieldSourceNaturality

/-! # A common closure for the original pointed cyclic cover charts -/

public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ProjSpace AlgebraicCurve
open scoped RatFunc

namespace AnabelianGeometry.WeightFiltration

attribute [local instance] MvPolynomial.gradedAlgebra Polynomial.algebra
  Stacks.AlgebraicGeometry.ProjPolyChart.isIntegral_proj

/-- The fixed geometric cover lift and its chart identify its original
ambient field with one closure of the common coordinate field. -/
theorem exists_cyclicCover_ambientEquiv
    {R F G Ω : Type} [Field R] [Field F] [Field G] [Field Ω]
    [Algebra F G] [Algebra F Ω] [IsAlgClosure F Ω]
    (c : R ≃+* G) (j : G →ₐ[F] Ω) :
    ∃ e : Ω ≃+* AlgebraicClosure R,
      e.toRingHom.comp (j.toRingHom.comp c.toRingHom) = algebraMap R (AlgebraicClosure R) := by
  let : Algebra G Ω := j.toRingHom.toAlgebra
  let : Algebra R Ω := (j.toRingHom.comp c.toRingHom).toAlgebra
  let : Algebra R G := c.toRingHom.toAlgebra
  let : IsScalarTower F G Ω := IsScalarTower.of_algebraMap_eq (fun x => (j.commutes x).symm)
  let : IsScalarTower R G Ω := IsScalarTower.of_algebraMap_eq' rfl
  let : IsAlgClosure G Ω := ⟨IsAlgClosure.isAlgClosed F, Algebra.IsAlgebraic.tower_top (K := F) G⟩
  let : Algebra.IsAlgebraic R G := ⟨fun x => by
    obtain ⟨z, rfl⟩ := c.surjective x
    exact isAlgebraic_algebraMap z⟩
  let : IsAlgClosure R Ω := IsAlgClosure.ofAlgebraic R G Ω
  let E := IsAlgClosure.equiv R Ω (AlgebraicClosure R)
  exact ⟨E.toRingEquiv, RingHom.ext E.commutes⟩

/-- The chart on the actual arithmetic normalization uses the same
function-field map as its comparison with the named split cover. -/
theorem rationalConfiguration_coverChart_functionFieldMap
    (k : Type) [Field k] [Infinite k]
    (s : Finset (Projectivization k (k × k))) {X : Scheme} [IsIntegral X]
    (J : X ≅ (rationalConfigurationOpen s : Scheme)) :
    let M := projectiveLineRatFuncModel k
    let i : (rationalConfigurationOpen s : Scheme) ⟶ M.C := (rationalConfigurationOpen s).ι
    let j := J.hom ≫ i
    let : IsOpenImmersion j := inferInstanceAs
      (IsOpenImmersion (J.hom ≫ (rationalConfigurationOpen s).ι))
    (J.hom.denseFieldMap J.hom.homeomorph.surjective.denseRange).comp
      (rationalConfigurationArithmeticFunctionFieldEquiv k s).toRingHom =
        (M.ffEquiv.trans j.functionFieldRingEquivOfIsOpenImmersion).toRingHom := by
  intro M i j hOpen
  let : IsOpenImmersion i := inferInstanceAs (IsOpenImmersion (rationalConfigurationOpen s).ι)
  have hi : DenseRange i := i.denseRange_of_isOpenImmersion
  have he := EtaleFundamentalGroups.functionFieldMap_comp_of_dense i hi J.hom
    J.hom.homeomorph.surjective.denseRange
  apply RingHom.ext
  intro r
  exact DFunLike.congr_fun he (M.ffEquiv r)

/-- The common chart transport computes the original arithmetic cover's
point, leaving both the arithmetic and geometric coefficient embeddings exact. -/
theorem exists_cyclicCover_sharedChartPoint
    (k κ : Type) [Field k] [CharZero k] [Field κ] [Algebra k κ] [IsAlgClosed κ] [IsAlgClosure k κ]
    {F G Ω : Type} [Field F] [Field G] [Field Ω]
    [Algebra F G] [Algebra F Ω] [IsAlgClosure F Ω]
    [Algebra κ F] [Algebra κ G] [IsScalarTower κ F G]
    (c : RatFunc κ ≃ₐ[κ] G) (j : G →ₐ[F] Ω)
    (s : Finset (Projectivization k (k × k))) {X : Scheme} [IsIntegral X]
    (J : X ≅ (rationalConfigurationOpen s : Scheme))
    (C : RatFunc k ≃+* X.functionField)
    (i : X.functionField →+* Ω) (f : X.functionField →+* G) (hi : j.toRingHom.comp f = i)
    (hf : c.toRingHom.comp (algebraMap (RatFunc k) (RatFunc κ)) = f.comp C.toRingHom)
    (hC : (J.hom.denseFieldMap J.hom.homeomorph.surjective.denseRange).comp
      (rationalConfigurationArithmeticFunctionFieldEquiv k s).toRingHom = C.toRingHom) :
    let Z := AlgebraicClosure (RatFunc κ)
    let : Algebra (originalFieldGeometricScheme k κ s).functionField Z :=
      rationalConfigurationSharedAmbientAlgebra k κ s Z
    let : Algebra X.functionField Ω := i.toAlgebra
    ∃ e : Ω ≃+* Z,
      e.toRingHom.comp (j.toRingHom.comp c.toRingHom) = algebraMap (RatFunc κ) Z ∧
      (∀ a : κ, e (algebraMap F Ω (algebraMap κ F a)) =
        algebraMap (RatFunc κ) Z (algebraMap κ (RatFunc κ) a)) ∧
      Spec.map (CommRingCat.ofHom e.toRingHom) ≫ X.genericExtensionMorphism Ω ≫ J.hom =
        rationalConfigurationArithmeticBasePoint k κ s Z := by
  intro Z shared original
  obtain ⟨e, he⟩ := exists_cyclicCover_ambientEquiv c.toRingEquiv j
  let : Algebra X.functionField Z := (e.toRingHom.comp i).toAlgebra
  have hΩ : (algebraMap X.functionField Z).comp C.toRingHom =
      (algebraMap (RatFunc κ) Z).comp (algebraMap (RatFunc k) (RatFunc κ)) := by
    apply RingHom.ext
    intro z
    change e (i (C z)) = algebraMap (RatFunc κ) Z (algebraMap (RatFunc k) (RatFunc κ) z)
    calc
      e (i (C z)) = e (j (f (C z))) := congrArg e (DFunLike.congr_fun hi (C z)).symm
      _ = e (j (c (algebraMap (RatFunc k) (RatFunc κ) z))) :=
        congrArg (fun t => e (j t)) (DFunLike.congr_fun hf z).symm
      _ = _ := DFunLike.congr_fun he (algebraMap (RatFunc k) (RatFunc κ) z)
  have hpt := rationalConfiguration_sharedCoverChart_point k κ s J C Z
    (X.genericExtensionMorphism Z) rfl hC hΩ
  have hx : Spec.map (CommRingCat.ofHom e.toRingHom) ≫ X.genericExtensionMorphism Ω =
      X.genericExtensionMorphism Z := by
    simp only [Scheme.genericExtensionMorphism, ← Spec.map_comp_assoc]
    rfl
  refine ⟨e, he, ?_, ?_⟩
  · intro a
    calc
      e (algebraMap F Ω (algebraMap κ F a)) =
          e (j (algebraMap F G (algebraMap κ F a))) :=
        congrArg e (j.commutes (algebraMap κ F a)).symm
      _ = e (j (c (algebraMap κ (RatFunc κ) a))) := by
        rw [← IsScalarTower.algebraMap_apply κ F G, c.commutes]
      _ = _ := DFunLike.congr_fun he (algebraMap κ (RatFunc κ) a)
  · exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ J.hom) hx).trans hpt)

end AnabelianGeometry.WeightFiltration

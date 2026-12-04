/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.CoefficientGeometricCoverFiber

/-! # The literal projected point of a geometric covering field -/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.PreGaloisCategory
open AlgebraicGeometry AlgebraicGeometry.FiniteEtale EtaleFundamentalGroups
open EtaleFundamentalGroups.Inertia AlgebraicCurve KummerTheory

namespace AnabelianGeometry.WeightFiltration

/-- The generic point defined by the chosen geometric fibre embedding
projects to the chosen point of the original arithmetic cover. -/
theorem coefficientGeometricCover_genericPoint
    (k κ Ω : Type) [Field k] [Field κ] [Field Ω] [Algebra k κ] [IsSepClosed Ω]
    {X : Scheme} (f : X ⟶ Spec (.of k)) (V : FiniteEtale X)
    [IsIntegral (pullback (Spec.algebraMap k κ) f : Scheme)]
    [IsNormalIntegral (pullback (Spec.algebraMap k κ) f : Scheme)]
    [IsLocallyNoetherian (pullback (Spec.algebraMap k κ) f : Scheme)]
    [Algebra (pullback (Spec.algebraMap k κ) f : Scheme).functionField Ω]
    [IsConnected (coefficientGeometricCover (κ := κ) f V)] :
    let α := Spec.algebraMap k κ
    let Y := (pullback α f : Scheme)
    let d := pullback.snd α (V.hom ≫ f)
    let u := pullback.snd α f
    let W := coefficientGeometricCover (κ := κ) f V
    let y := Y.genericExtensionMorphism Ω
    let x := y ≫ u
    ∀ w : (fiber y).obj W,
    let : IsIntegral W.left := isIntegral_left_of_isConnected_finiteEtale W
    let F := Y.functionField
    let L := W.left.functionField
    let : Algebra F L := finiteEtaleFunctionFieldAlgebra W
    let g := fiberObjEquivHom y W w
    let j := finiteEtaleGenericHomFunctionFieldAlgHom W g
    let : Algebra L Ω := j.toRingHom.toAlgebra
    let z := W.left.genericExtensionMorphism Ω
    let e := coefficientGeometricCoverIso (κ := κ) f V
    let w₀ := cartesianCoverFiberEquiv u y V W e w
    z ≫ W.hom = y ∧ (fiberObjEquivHom x V w₀).left = z ≫ d := by
  intro α Y d u W y x w hInt F L fFL g j fLO z E w₀
  have hz : z ≫ W.hom = y := finiteEtaleGenericHomFunctionFieldAlgHom_spec_comp W g
  have hz' : z = g.left := finiteEtaleGenericHomFunctionFieldAlgHom_spec W g
  have hpoint := cartesianCoverFiberEquiv_left u y V W E w
  have he := coefficientGeometricCoverIso_hom_fst (κ := κ) f V
  have h : (fiberObjEquivHom x V w₀).left = g.left ≫ d :=
    hpoint.trans (congrArg (g.left ≫ ·) he)
  exact ⟨hz, h.trans (congrArg (· ≫ d) hz'.symm)⟩

/-- The original embedding chosen by the finite fibre point is the
embedding used by the single coefficient lift on the curve and cover. -/
theorem exists_coefficientGeometricCover_commonSource
    (k κ Ω : Type) [Field k] [Field κ] [Field Ω] [Algebra k κ] [IsSepClosed Ω]
    [Algebra κ Ω]
    {X : Scheme} (f : X ⟶ Spec (.of k)) (V : FiniteEtale X)
    [IsIntegral (pullback (Spec.algebraMap k κ) f : Scheme)]
    [IsNormalIntegral (pullback (Spec.algebraMap k κ) f : Scheme)]
    [IsLocallyNoetherian (pullback (Spec.algebraMap k κ) f : Scheme)]
    [Algebra (pullback (Spec.algebraMap k κ) f : Scheme).functionField Ω]
    [IsSepClosure (pullback (Spec.algebraMap k κ) f : Scheme).functionField Ω]
    [IsConnected (coefficientGeometricCover (κ := κ) f V)] :
    let α := Spec.algebraMap k κ
    let Y := (pullback α f : Scheme)
    let W := coefficientGeometricCover (κ := κ) f V
    let d := pullback.snd α (V.hom ≫ f)
    let y := Y.genericExtensionMorphism Ω
    ∀ (w : (fiber y).obj W) (σ : Gal(κ/k)) (_hy : y ≫ pullback.fst α f = ξ κ Ω),
    let : IsIntegral W.left := isIntegral_left_of_isConnected_finiteEtale W
    let : IsIntegral (pullback α (V.hom ≫ f) : Scheme) := inferInstanceAs (IsIntegral W.left)
    let F := Y.functionField
    let L := W.left.functionField
    let : Algebra F L := finiteEtaleFunctionFieldAlgebra W
    let j := finiteEtaleGenericHomFunctionFieldAlgHom W (fiberObjEquivHom y W w)
    let : Algebra L Ω := j.toRingHom.toAlgebra
    let z := W.left.genericExtensionMorphism Ω
    let θ := (coefficientBaseChangeIso k κ f σ).hom.functionFieldRingEquivOfIsOpenImmersion
    let Θ :=
      (coefficientBaseChangeIso k κ (V.hom ≫ f) σ).hom.functionFieldRingEquivOfIsOpenImmersion
    ∃ a : Ω ≃+* Ω,
      (∀ t : F, a (algebraMap F Ω t) = algebraMap F Ω (θ t)) ∧
      (∀ t : L, a (algebraMap L Ω t) = algebraMap L Ω (Θ t)) ∧
      a.toRingHom.comp (algebraMap κ Ω) = (algebraMap κ Ω).comp σ.toRingHom ∧
      Spec.map (CommRingCat.ofHom a.toRingHom) ≫ (z ≫ d) = z ≫ d := by
  intro α Y W d y w σ hy hInt hInt' F L fFL j fLO z θ Θ
  let Z := (pullback α (V.hom ≫ f) : Scheme)
  let : Algebra Z.functionField Ω := fLO
  let : IsScalarTower F L Ω := IsScalarTower.of_algebraMap_eq'
    (RingHom.ext fun t => (j.commutes t).symm)
  let : Algebra.IsSeparable F L := isSeparable_functionField_of_finiteEtale_isConnected W
  let : IsSepClosure Z.functionField Ω :=
    ⟨IsSepClosure.sep_closed F, Algebra.isSeparable_tower_top_of_isSeparable F L Ω⟩
  have hz : Z.genericExtensionMorphism Ω ≫ coefficientModelMap α f V.hom = y :=
    finiteEtaleGenericHomFunctionFieldAlgHom_spec_comp W (fiberObjEquivHom y W w)
  have hf := exists_coefficientSourceLift_of_cover k κ f V.hom Ω
  obtain ⟨a, hF, hL, hκ, _, hz⟩ := hf hz hy σ
  exact ⟨a, hF, hL, hκ, hz⟩

/-- The common absolute source lift belongs to the stabilizer of the given
arithmetic covering point and acts by conjugation on the absolute geometric group. -/
theorem exists_coefficientGeometricCover_stabilizerSource
    (k κ Ω : Type) [Field k] [Field κ] [Field Ω] [Algebra k κ] [IsSepClosed Ω]
    [IsSepClosure k κ] [IsSepClosed κ] [Algebra κ Ω] [Algebra k Ω] [IsScalarTower k κ Ω]
    {X : Scheme} [CompactSpace X] [QuasiSeparatedSpace X]
    (f : X ⟶ Spec (.of k)) (V : FiniteEtale X)
    [IsIntegral (pullback (Spec.algebraMap k κ) f : Scheme)]
    [IsNormalIntegral (pullback (Spec.algebraMap k κ) f : Scheme)]
    [IsLocallyNoetherian (pullback (Spec.algebraMap k κ) f : Scheme)]
    [Algebra (pullback (Spec.algebraMap k κ) f : Scheme).functionField Ω]
    [IsSepClosure (pullback (Spec.algebraMap k κ) f : Scheme).functionField Ω]
    [IsConnected (coefficientGeometricCover (κ := κ) f V)] :
    let α := Spec.algebraMap k κ
    let Y := (pullback α f : Scheme)
    let W := coefficientGeometricCover (κ := κ) f V
    let u := pullback.snd α f
    let y := Y.genericExtensionMorphism Ω
    let x := y ≫ u
    ∀ (w : (fiber y).obj W) (σ : Gal(κ/k)) (_hy : y ≫ pullback.fst α f = ξ κ Ω)
      (hx : x ≫ f = ξ k Ω)
      (_halign : fieldFiberExtensionIso k κ Ω ≪≫ (eqToIso (congrArg fiber hx)).symm =
        ((nonempty_fiber_iso (x ≫ f) (ξ k κ)).some).symm),
    let : IsIntegral W.left := isIntegral_left_of_isConnected_finiteEtale W
    let : IsIntegral (pullback α (V.hom ≫ f) : Scheme) := inferInstanceAs (IsIntegral W.left)
    let F := Y.functionField
    let L := W.left.functionField
    let : Algebra F L := finiteEtaleFunctionFieldAlgebra W
    let j := finiteEtaleGenericHomFunctionFieldAlgHom W (fiberObjEquivHom y W w)
    let : Algebra L Ω := j.toRingHom.toAlgebra
    let θ := (coefficientBaseChangeIso k κ f σ).hom.functionFieldRingEquivOfIsOpenImmersion
    let Θ :=
      (coefficientBaseChangeIso k κ (V.hom ≫ f) σ).hom.functionFieldRingEquivOfIsOpenImmersion
    let w₀ := cartesianCoverFiberEquiv u y V W (coefficientGeometricCoverIso (κ := κ) f V) w
    let m := (fundamentalGroupHom u y).toMonoidHom.comp
      (absoluteGenericGaloisToFundamentalGroup Y Ω)
    ∃ (a : Ω ≃+* Ω) (ha : ∀ t : F, a (algebraMap F Ω t) = algebraMap F Ω (θ t)),
      (∀ t : L, a (algebraMap L Ω t) = algebraMap L Ω (Θ t)) ∧
      a.toRingHom.comp (algebraMap κ Ω) = (algebraMap κ Ω).comp σ.toRingHom ∧
      ∃ γ : π₁ᵉᵗ(x), γ ∈ MulAction.stabilizer π₁ᵉᵗ(x) w₀ ∧
        arithmeticFundamentalGroupHom k κ f x γ = σ ∧
        ∀ ρ : Gal(Ω/F), m (semilinearGaloisConjugateEquiv θ a ha ρ) = γ * m ρ * γ⁻¹ := by
  intro α Y W u y x w σ hy hx halign hInt hInt' F L fFL j fLO θ Θ w₀ m
  let d := pullback.snd α (V.hom ≫ f)
  obtain ⟨a, ha, ha', haκ, hfixz⟩ :=
    exists_coefficientGeometricCover_commonSource k κ Ω f V w σ hy
  let z := W.left.genericExtensionMorphism Ω
  let wV := fiberObjEquivHom x V w₀
  have hzV : wV.left = z ≫ d := (coefficientGeometricCover_genericPoint k κ Ω f V w).2
  have hz : (z ≫ d) ≫ V.hom = x := (congrArg (· ≫ V.hom) hzV).symm.trans wV.w
  have hw : (fiberObjEquivHom x V).symm (Over.homMk (z ≫ d) hz) = w₀ := by
    apply (fiberObjEquivHom x V).injective
    rw [Equiv.apply_symm_apply]
    exact Over.OverMorphism.ext hzV.symm
  have hfixx : Spec.map (CommRingCat.ofHom a.toRingHom) ≫ x = x :=
    (congrArg (Spec.map (CommRingCat.ofHom a.toRingHom) ≫ ·) hz).symm.trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ V.hom) hfixz).trans hz))
  let γ := Aut.of (fiberSourceIso x (Scheme.Spec.mapIso a.toCommRingCatIso.op) ≪≫
    eqToIso (congrArg fiber hfixx))
  have h := coefficientSourceLift_cover_arithmetic_label
    k κ Ω f V x (z ≫ d) hz hx halign a σ haκ hfixz hfixx
  exact ⟨a, ha, ha', haκ, γ, hw ▸ h.1, h.2,
    absoluteGenericGalois_source_conjugation u θ a ha hfixx⟩

end AnabelianGeometry.WeightFiltration

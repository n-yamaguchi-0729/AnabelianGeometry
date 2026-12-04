/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.ClosedOpenTameTransport
public import Nyll.AnabelianGeometry.WeightFiltration.BoundaryInertia.LiteralGeometricTameAtGeneric

/-! # The original residue arithmetic tame kernel of the completed closed open -/

public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open CategoryTheory.PreGaloisCategory NeronModelInfra ProCGroups ProCGroups.Abelian
open CategoryTheory.Limits AnabelianGeometry.WeightFiltration AlgebraicGeometry.SmoothProperCurve

namespace EtaleFundamentalGroups.Tame

private theorem tameComparison_of_eq_points
    {k Ω : Type} [Field k] [Field Ω]
    {Z W V : Scheme} [IsIntegral Z] [IsIntegral W] [IsIntegral V]
    (d : Z ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 d]
    (j : W ⟶ Z) (j₀ : V ⟶ Z) [IsOpenImmersion j] [IsOpenImmersion j₀] (J : W ≅ V)
    {x x' : Spec (.of Ω) ⟶ W} {y y' : Spec (.of Ω) ⟶ V}
    (h₁ : x' = x) (h₂ : y' = y) (h : x ≫ J.hom = y) (h' : x' ≫ J.hom = y')
    (a : π₁ᵗ(d, j, x') ≃ₜ* π₁ᵗ(d, j₀, y'))
    (ha : ∀ z, a (tameProjection d j x' z) =
      tameProjection d j₀ y' (pointedFundamentalGroupHom J.hom x' y' h' z)) :
    ∃ A : π₁ᵗ(d, j, x) ≃ₜ* π₁ᵗ(d, j₀, y),
      ∀ z, A (tameProjection d j x z) =
        tameProjection d j₀ y (pointedFundamentalGroupHom J.hom x y h z) := by
  subst x'
  subst y'
  exact ⟨a, ha⟩

/-- Compare the canonical generic points on isomorphic opens in the same
compactification, using the same embedding of its function field. -/
private theorem exists_genericTameEquiv_openIso
    {k Ω : Type} [Field k] [Field Ω] [IsSepClosed Ω]
    {Z W V : Scheme} [IsIntegral Z] [IsIntegral W] [IsIntegral V]
    (d : Z ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 d]
    (j : W ⟶ Z) (j₀ : V ⟶ Z) [IsOpenImmersion j] [IsOpenImmersion j₀]
    (J : W ≅ V) (hJ : J.hom ≫ j₀ = j)
    [Algebra W.functionField Ω] [IsSepClosure W.functionField Ω]
    [Algebra V.functionField Ω] [IsSepClosure V.functionField Ω]
    (hScalar : (algebraMap W.functionField Ω).comp
      j.functionFieldRingEquivOfIsOpenImmersion.toRingHom =
      (algebraMap V.functionField Ω).comp j₀.functionFieldRingEquivOfIsOpenImmersion.toRingHom)
    (r : ℕ) [Fact r.Prime] [CharP k r] :
    let x := W.genericExtensionMorphism Ω
    let y := V.genericExtensionMorphism Ω
    ∃ (hxy : x ≫ J.hom = y) (A : π₁ᵗ(d, j, x) ≃ₜ* π₁ᵗ(d, j₀, y)),
      ∀ z, A (tameProjection d j x z) =
        tameProjection d j₀ y (pointedFundamentalGroupHom J.hom x y hxy z) := by
  intro x y
  let F := Z.functionField
  let eW := j.functionFieldRingEquivOfIsOpenImmersion
  let eV := j₀.functionFieldRingEquivOfIsOpenImmersion
  let _ : Algebra F W.functionField := eW.toRingHom.toAlgebra
  let _ : Algebra F V.functionField := eV.toRingHom.toAlgebra
  let _ : Algebra F Ω := ((algebraMap W.functionField Ω).comp eW.toRingHom).toAlgebra
  let _ : IsScalarTower F W.functionField Ω := IsScalarTower.of_algebraMap_eq' rfl
  let _ : IsScalarTower F V.functionField Ω :=
    IsScalarTower.of_algebraMap_eq (RingHom.congr_fun hScalar)
  have hW : (algebraMap F Ω).comp eW.symm.toRingHom =
      (RingEquiv.refl Ω).toRingHom.comp (algebraMap W.functionField Ω) := by
    apply RingHom.ext
    intro z
    exact congrArg (algebraMap W.functionField Ω) (eW.apply_symm_apply z)
  let _ : Algebra.IsSeparable F Ω :=
    Algebra.IsSeparable.of_equiv_equiv eW.symm (RingEquiv.refl Ω) hW
  let _ : IsSepClosure F Ω := ⟨inferInstance, inferInstance⟩
  let p := W.functionFieldChartPoint eW
  let q := (V : Scheme).functionFieldChartPoint eV
  obtain ⟨hpd, hpp, _⟩ := Scheme.functionFieldChartPoint_isDominant_isPreimmersion_quasiCompact W eW
  obtain ⟨hqd, hqp, _⟩ :=
    Scheme.functionFieldChartPoint_isDominant_isPreimmersion_quasiCompact V eV
  let _ : IsDominant p := hpd
  let _ : IsPreimmersion p := hpp
  let _ : IsDominant q := hqd
  let _ : IsPreimmersion q := hqp
  have hp : p ≫ j = (Z : Scheme).fromSpecStalk (genericPoint Z) :=
    (Scheme.functionFieldChartPoint_comp_openImmersion (RingEquiv.refl F) j).trans
      (Scheme.functionFieldChartPoint_refl Z)
  have hq : q ≫ j₀ = (Z : Scheme).fromSpecStalk (genericPoint Z) :=
    (Scheme.functionFieldChartPoint_comp_openImmersion (RingEquiv.refl F) j₀).trans
      (Scheme.functionFieldChartPoint_refl Z)
  have hJpq : p ≫ J.hom = q := by
    apply (cancel_mono j₀).mp
    rw [Category.assoc, hJ, hp, hq]
  have hx : x = ξ F Ω ≫ p :=
    (Category.comp_id x).symm.trans (Scheme.functionFieldChartPoint_hchartpoint W eW)
  have hy : y = ξ F Ω ≫ q :=
    (Category.comp_id y).symm.trans
      (Scheme.functionFieldChartPoint_hchartpoint_of_hfield (Ω := Ω) V eV rfl)
  have hxy : x ≫ J.hom = y := by rw [hx, hy, Category.assoc, hJpq]
  obtain ⟨a, ha⟩ := exists_tameEquiv_openIso_of_sameCompactification
    (Ω := Ω) d j j₀ r J hJ p q hp hq hJpq (Scheme.functionFieldChartPoint_cancel W eW)
    (Scheme.functionFieldChartPoint_cancel V eV) eW.surjective eV.surjective
  obtain ⟨A, hA⟩ := tameComparison_of_eq_points d j j₀ J hx.symm hy.symm hxy _ a ha
  exact ⟨hxy, A, hA⟩

/-- The completed closed open, embedded in the original geometric
compactification, has the geometric kernel of the original residue arithmetic
group. The comparison is evaluated on the original étale representatives. -/
theorem exists_closedNativeTameKernel_of_openComparison
    (k κ : Type) [Field k] [Field κ] [IsAlgClosed κ] [Algebra k κ]
    [IsAlgClosure k κ] [IsSepClosure k κ]
    {C U W : Scheme} [IsIntegral C] [IsIntegral U] [IsIntegral W]
    [CompactSpace U] [QuasiSeparatedSpace U]
    (c : C ⟶ Spec (.of k)) [IsProper c] [SmoothOfRelativeDimension 1 c]
    [GeometricallyIntegral c] (i : U ⟶ C) [IsOpenImmersion i]
    (r : ℕ) [Fact r.Prime] [CharP k r] :
    let β := Spec.algebraMap k κ
    let Z := pullback c β
    let V := pullback β (i ≫ c)
    let d := pullback.snd c β
    let v := pullback.snd β (i ≫ c)
    let j₀ := EtaleFundamentalGroups.coefficientModelMap β c i ≫ (pullbackSymmetry β c).hom
    let _ : IsIntegral Z := isIntegral_pullback_Spec_field k c β
    ∀ (j : W ⟶ Z) [IsOpenImmersion j] (J : W ≅ V), J.hom ≫ j₀ = j →
    let Ω := SeparableClosure W.functionField
    let x := W.genericExtensionMorphism Ω
    ∃ (_ : Algebra V.functionField Ω) (_ : IsSepClosure V.functionField Ω)
      (y : Spec (.of Ω) ⟶ V) (hy : x ≫ J.hom = y)
      (E : π₁ᵗ(d, j, x) ≃ₜ* (tameArithmeticProjection k κ c i (y ≫ v)).ker),
      y = (V : Scheme).genericExtensionMorphism Ω ∧
      ∀ z, (E (tameProjection d j x z)).val =
        tameProjection c i (y ≫ v) (fundamentalGroupHom v y
          (pointedFundamentalGroupHom J.hom x y hy z)) := by
  intro β Z V d v j₀ hIntZ j hOpen J hJ Ω x
  let jV := EtaleFundamentalGroups.coefficientModelMap β c i
  let _ : IsOpenImmersion jV := originalGeometricOpen_isOpenImmersion k κ c i
  let _ : IsOpenImmersion j₀ := inferInstanceAs
    (IsOpenImmersion (jV ≫ (pullbackSymmetry β c).hom))
  let _ : IsIntegral V := originalGeometricOpen_isIntegral k κ c i
  let _ : CharP κ r := charP_of_injective_ringHom (algebraMap k κ).injective r
  let eW := j.functionFieldRingEquivOfIsOpenImmersion
  let eV := j₀.functionFieldRingEquivOfIsOpenImmersion
  let e := eV.symm.trans eW
  let _ : Algebra V.functionField Ω :=
    ((algebraMap W.functionField Ω).comp e.toRingHom).toAlgebra
  have hV : (algebraMap V.functionField Ω).comp e.symm.toRingHom =
      (RingEquiv.refl Ω).toRingHom.comp (algebraMap W.functionField Ω) := by
    apply RingHom.ext
    intro z
    exact congrArg (algebraMap W.functionField Ω) (e.apply_symm_apply z)
  let _ : Algebra.IsSeparable V.functionField Ω :=
    Algebra.IsSeparable.of_equiv_equiv e.symm (RingEquiv.refl Ω) hV
  let _ : IsSepClosure V.functionField Ω := ⟨inferInstance, inferInstance⟩
  have hScalar : (algebraMap W.functionField Ω).comp eW.toRingHom =
      (algebraMap V.functionField Ω).comp eV.toRingHom := by
    apply RingHom.ext
    intro z
    change algebraMap W.functionField Ω (eW z) = algebraMap W.functionField Ω (e (eV z))
    exact congrArg (algebraMap W.functionField Ω ∘ eW) (eV.symm_apply_apply z).symm
  let y := (V : Scheme).genericExtensionMorphism Ω
  obtain ⟨hxy, A, hA⟩ := exists_genericTameEquiv_openIso (Ω := Ω) d j j₀ J hJ hScalar r
  obtain ⟨B, hB, _⟩ := existsUnique_literalGeometricTameArithmeticKernelEquiv
    k κ c i r (Ω := Ω)
  exact ⟨inferInstance, inferInstance, y, hxy, A.trans B, rfl, fun z =>
    (congrArg (fun g => (B g).val) (hA z)).trans
      (hB (pointedFundamentalGroupHom J.hom x y hxy z))⟩

end EtaleFundamentalGroups.Tame

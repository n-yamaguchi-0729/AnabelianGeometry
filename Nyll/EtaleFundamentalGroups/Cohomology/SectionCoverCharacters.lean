/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.Cohomology.FrobeniusKernelCharacters
public import Nyll.EtaleFundamentalGroups.GeometricFiber.SectionCoverConnected
public import Nyll.ProCGroups.Abelian.SigmaCoverFrobenius
public import Nyll.EtaleFundamentalGroups.GaloisCovers.FunctionField
public import Nyll.EtaleFundamentalGroups.FiniteEtale.Integral
public import Nyll.EtaleFundamentalGroups.GeometricFiber.GenericPointSurjective
public import Nyll.ProCGroups.Topologies.Conjugation

/-!
# Frobenius characters of actual section-neighborhood covers

The selected generic point of a finite étale cover supplies its function-field
embedding into the original separable closure. The coefficient projection is
retained. Consequently the actual cohomological Frobenius is induced by an
original arithmetic Frobenius lift in that same cover.
-/

@[expose] public section

noncomputable section

universe u v

open AlgebraicGeometry CategoryTheory CategoryTheory.PreGaloisCategory TopologicalSpace
open AlgebraicGeometry.FiniteEtale EtaleCohomology.Classical ProCGroups.Abelian
open EtaleCohomology (finiteFieldFrobeniusRationalEllAdicCohomology)
open scoped TensorProduct

namespace EtaleFundamentalGroups.Cohomology

private theorem rationalPadicCharacterCongr_naturality
    {A : Type u} {B : Type v}
    [Group A] [TopologicalSpace A] [Group B] [TopologicalSpace B]
    (e : A ≃ₜ* B) (u : A →ₜ* A) (v : B →ₜ* B)
    (he : ∀ x, e (u x) = v (e x)) (ℓ : ℕ) [Fact ℓ.Prime] :
    let _moduleA := padicCharacterModule ℓ A
    let _moduleB := padicCharacterModule ℓ B
    let C := (padicCharacterCongr ℓ e.symm).baseChange ℤ_[ℓ] ℚ_[ℓ] _ _
    C.toLinearMap.comp ((padicCharacterPullback ℓ u).baseChange ℚ_[ℓ]) =
      ((padicCharacterPullback ℓ v).baseChange ℚ_[ℓ]).comp C.toLinearMap := by
  intro _moduleA _moduleB C
  let C₀ := padicCharacterCongr ℓ e.symm
  have hC (χ : Additive (A →ₜ* Multiplicative ℤ_[ℓ])) :
      C₀ (padicCharacterPullback ℓ u χ) = padicCharacterPullback ℓ v (C₀ χ) := by
    apply ContinuousMonoidHom.ext
    intro x
    change χ.toMul (u (e.symm x)) = χ.toMul (e.symm (v x))
    apply congrArg χ.toMul
    apply e.injective
    rw [he, e.apply_symm_apply, e.apply_symm_apply]
  apply TensorProduct.AlgebraTensorModule.ext
  intro c χ
  change (c ⊗ₜ[ℤ_[ℓ]] C₀ (padicCharacterPullback ℓ u χ)) =
    c ⊗ₜ[ℤ_[ℓ]] (padicCharacterPullback ℓ v (C₀ χ))
  exact congrArg (fun ψ => c ⊗ₜ[ℤ_[ℓ]] ψ) (hC χ)

variable (k L : Type u) [Field k] [Fintype k] [Field L]
  [Algebra k L] [IsSepClosure k L]
  {X : Scheme.{u}} [IsIntegral X] [IsNormalIntegral X] [IsLocallyNoetherian X]
  [CompactSpace X] [QuasiSeparatedSpace X]
  (f : X ⟶ Spec (.of k))
  {Ω : Type u} [Field Ω] [IsSepClosed Ω]
  [Algebra X.functionField Ω] [IsSepClosure X.functionField Ω]
  [Algebra k Ω] [Algebra L Ω] [IsScalarTower k L Ω]

local notation "b" => Spec.map (CommRingCat.ofHom (algebraMap k L))

omit [CompactSpace X] [QuasiSeparatedSpace X] in
/-- The original generic lift of a connected finite étale cover supplies its
own Frobenius character comparison, with no new coefficient embedding. -/
theorem exists_finiteEtale_arithmeticFrobenius_characterComparison
    (A : FiniteEtale X) [IsConnected A]
    [CompactSpace A.left] [QuasiSeparatedSpace A.left]
    [ConnectedSpace ↑(Limits.pullback b (A.hom ≫ f))]
    (y : Spec (.of Ω) ⟶ Limits.pullback b (A.hom ≫ f))
    (hX : (y ≫ Limits.pullback.snd b (A.hom ≫ f)) ≫ A.hom =
      X.genericExtensionMorphism Ω)
    (hL : y ≫ Limits.pullback.fst b (A.hom ≫ f) =
      Spec.map (CommRingCat.ofHom (algebraMap L Ω)))
    (ℓ : ℕ) [Fact ℓ.Prime] :
    let _overA : A.left.Over (Spec (.of k)) := ⟨A.hom ≫ f⟩
    let _connectedA : ConnectedSpace ↑(Limits.pullback b (A.left ↘ Spec (.of k))) := by
      change ConnectedSpace ↑(Limits.pullback b (A.hom ≫ f))
      infer_instance
    let πA := arithmeticFundamentalGroupHom k L (A.hom ≫ f)
      (y ≫ Limits.pullback.snd b (A.hom ≫ f))
    let _moduleKernel := padicCharacterModule ℓ πA.toMonoidHom.ker
    ∃ g : Aut (fiber (y ≫ Limits.pullback.snd b (A.hom ≫ f))),
      πA g = FiniteField.frobeniusAlgEquivOfAlgebraic k L ∧
      ∀ a : rationalEllAdicCohomology ℓ (Limits.pullback (A.hom ≫ f) b) 1,
        rationalConstantFieldKernelCharacterEquiv k L A.left y ℓ
            (finiteFieldFrobeniusRationalEllAdicCohomology k L A.left ℓ 1 a) =
          ((padicCharacterPullback ℓ (ContinuousMonoidHom.ofClass
            (ProCGroups.Subgroup.conjNormalContinuousMulEquiv πA.toMonoidHom.ker g))).baseChange
              ℚ_[ℓ]) (rationalConstantFieldKernelCharacterEquiv k L A.left y ℓ a) := by
  intro _overA _connectedA πA _moduleKernel
  let : IsIntegral A.left := isIntegral_left_of_isConnected_finiteEtale A
  let : IsNormalIntegral A.left := isNormalIntegral_left_of_isConnected_finiteEtale A
  let : Algebra X.functionField A.left.functionField := finiteEtaleFunctionFieldAlgebra A
  let q : Over.mk (X.genericExtensionMorphism Ω) ⟶ A.toComma :=
    Over.homMk (y ≫ Limits.pullback.snd b (A.hom ≫ f)) hX
  let β := finiteEtaleGenericHomFunctionFieldAlgHom A q
  let : Algebra A.left.functionField Ω := β.toRingHom.toAlgebra
  let : IsScalarTower X.functionField A.left.functionField Ω :=
    IsScalarTower.of_algebraMap_eq (fun a => (β.commutes a).symm)
  let : IsSepClosure A.left.functionField Ω :=
    ⟨inferInstance, Algebra.isSeparable_tower_top_of_isSeparable
      X.functionField A.left.functionField Ω⟩
  let j := A.left.fromSpecStalk (genericPoint A.left)
  have hgeneric : Spec.map (CommRingCat.ofHom (algebraMap A.left.functionField Ω)) ≫ j =
      y ≫ Limits.pullback.snd b (A.hom ≫ f) :=
    finiteEtaleGenericHomFunctionFieldAlgHom_spec A q
  let : Algebra k A.left.functionField := (Spec.preimage (j ≫ (A.hom ≫ f))).hom.toAlgebra
  have hstructure : Spec.map (CommRingCat.ofHom (algebraMap k A.left.functionField)) =
      j ≫ (A.hom ≫ f) := Spec.map_preimage _
  have hbase : (y ≫ Limits.pullback.snd b (A.hom ≫ f)) ≫ (A.hom ≫ f) =
      Spec.map (CommRingCat.ofHom (algebraMap k Ω)) := by
    rw [Category.assoc, ← Limits.pullback.condition, ← Category.assoc, hL]
    exact fieldGeometricPoint_comp k L Ω
  have htower : (algebraMap A.left.functionField Ω).comp
      (algebraMap k A.left.functionField) = algebraMap k Ω := by
    have hc : CommRingCat.ofHom ((algebraMap A.left.functionField Ω).comp
        (algebraMap k A.left.functionField)) =
        CommRingCat.ofHom (algebraMap k Ω) := by
      apply Spec.map_injective
      rw [CommRingCat.ofHom_comp, Spec.map_comp, hstructure, ← Category.assoc]
      rw [hgeneric]
      exact hbase
    exact congrArg CommRingCat.Hom.hom hc
  let : IsScalarTower k A.left.functionField Ω :=
    IsScalarTower.of_algebraMap_eq' htower.symm
  let : IsDominant j := AlgebraicGeometry.isDominant_fromSpecStalk_genericPoint A.left
  let : QuasiCompact j :=
    { isCompact_preimage := fun U _ _ => (Set.toFinite (j ⁻¹' U)).isCompact }
  exact exists_arithmeticFrobenius_characterComparison k L A.left.functionField Ω
    A.left j y ℓ hgeneric.symm hL

/-- The actual rational H¹ of each first-section neighborhood is the character
module of its original geometric subgroup. Its geometric Frobenius is induced
by an original arithmetic Frobenius lift belonging to that same cover. -/
theorem exists_firstSectionCover_characterFrobenius
    [ConnectedSpace ↑(Limits.pullback b f)]
    (xi : Spec (.of Ω) ⟶ Limits.pullback b f)
    (hX : xi ≫ Limits.pullback.snd b f = X.genericExtensionMorphism Ω)
    (hL : xi ≫ Limits.pullback.fst b f = Spec.map (CommRingCat.ofHom (algebraMap L Ω)))
    (ℓ : ℕ) [Fact ℓ.Prime] :
    let π := arithmeticFundamentalGroupHom k L f (xi ≫ Limits.pullback.snd b f)
    ∀ (H : OpenSubgroup (ArithmeticFirstQuotient π.toMonoidHom.ker))
      (s : (L ≃ₐ[k] L) →* ArithmeticFirstQuotient π.toMonoidHom.ker)
      (_hs : ∀ γ, arithmeticFirstProjection π (s γ) = γ)
      (_hH : s.range ≤ H.toSubgroup),
      let A := openSubgroupCover (fiber (xi ≫ Limits.pullback.snd b f))
        (firstCoverArithmeticSubgroup π.toMonoidHom.ker H)
      let _overA : A.left.Over (Spec (.of k)) := ⟨A.hom ≫ f⟩
      let G := firstCoverGeometricSubgroup π.toMonoidHom.ker H
      let _moduleG := padicCharacterModule ℓ G
      let V := rationalEllAdicCohomology ℓ (Limits.pullback (A.left ↘ Spec (.of k)) b) 1
      let W := TensorProduct ℤ_[ℓ] ℚ_[ℓ] (Additive (G →ₜ* Multiplicative ℤ_[ℓ]))
      let Φ : Module.End ℚ_[ℓ] V := finiteFieldFrobeniusRationalEllAdicCohomology k L A.left ℓ 1
      let Cg : ∀ (g : Aut (fiber (xi ≫ Limits.pullback.snd b f)))
          (_hg : arithmeticFirstMk π.toMonoidHom.ker g ∈ H), Module.End ℚ_[ℓ] W :=
        fun g hg =>
          let conjugation : G →ₜ* G := MixedAbelianProSigma.originalFirstCoverConjugation
            π.toMonoidHom.ker H g hg
          (padicCharacterPullback ℓ conjugation).baseChange ℚ_[ℓ]
      ∃ E : V ≃ₗ[ℚ_[ℓ]] W,
        ∃ (g : Aut (fiber (xi ≫ Limits.pullback.snd b f)))
          (hg : arithmeticFirstMk π.toMonoidHom.ker g ∈ H),
          π g = FiniteField.frobeniusAlgEquivOfAlgebraic k L ∧
          ∀ a : V, E (Φ a) = Cg g hg (E a) := by
  intro π H s hs hH A _overA G _moduleG V W Φ Cg
  obtain ⟨y, hy, EG, hyL, hjrange, hEG⟩ :=
    exists_firstSectionCoverGeometricEquiv k L X f xi H s hs hH
  have : CompactSpace ((Functor.fromPUnit X).obj A.right) :=
    inferInstanceAs (CompactSpace X)
  have : QuasiSeparatedSpace ((Functor.fromPUnit X).obj A.right) :=
    inferInstanceAs (QuasiSeparatedSpace X)
  let : CompactSpace A.left := QuasiCompact.compactSpace_of_compactSpace A.hom
  let : QuasiSeparatedSpace A.left := quasiSeparatedSpace_of_quasiSeparated A.hom
  let : ConnectedSpace ↑(Limits.pullback b (A.hom ≫ f)) :=
    connectedSpace_firstSectionCover k L X f xi H s hs hH
  let a := y ≫ Limits.pullback.snd b (A.hom ≫ f)
  let j := pointedFundamentalGroupHom A.hom a (xi ≫ Limits.pullback.snd b f) hy
  let πA := arithmeticFundamentalGroupHom k L (A.hom ≫ f) a
  let _moduleKernel := padicCharacterModule ℓ πA.toMonoidHom.ker
  let E₀ := geometricFundamentalGroupKernelEquiv k L A.left (A.hom ≫ f) y
  let EK : πA.toMonoidHom.ker ≃ₜ* G := E₀.symm.trans EG
  have hEK (v : πA.toMonoidHom.ker) :
      ((EK v).val : Aut (fiber (xi ≫ Limits.pullback.snd b f))) = j v.val := by
    change ((EG (E₀.symm v)).val : Aut (fiber (xi ≫ Limits.pullback.snd b f))) = j v.val
    rw [hEG]
    apply congrArg j
    exact (geometricFundamentalGroupKernelEquiv_apply k L A.left (A.hom ≫ f)
      y (E₀.symm v)).symm.trans
        (congrArg Subtype.val (E₀.apply_symm_apply v))
  obtain ⟨gA, hgA, hFrob⟩ := exists_finiteEtale_arithmeticFrobenius_characterComparison
    k L f A y (hy.trans hX) (hyL.trans hL) ℓ
  let g := j gA
  have hg : arithmeticFirstMk π.toMonoidHom.ker g ∈ H := hjrange.le ⟨gA, rfl⟩
  let cA := ContinuousMonoidHom.ofClass
    (ProCGroups.Subgroup.conjNormalContinuousMulEquiv πA.toMonoidHom.ker gA)
  let cG := MixedAbelianProSigma.originalFirstCoverConjugation π.toMonoidHom.ker H g hg
  have hconj (v : πA.toMonoidHom.ker) : EK (cA v) = cG (EK v) := by
    apply Subtype.ext
    apply Subtype.ext
    change ((EK (cA v)).val : Aut (fiber (xi ≫ Limits.pullback.snd b f))) =
      g * ((EK v).val : Aut (fiber (xi ≫ Limits.pullback.snd b f))) * g⁻¹
    rw [hEK, hEK]
    change j (gA * v.val * gA⁻¹) = j gA * j v.val * (j gA)⁻¹
    rw [map_mul, map_mul, map_inv]
  let CR := (padicCharacterCongr ℓ EK.symm).baseChange ℤ_[ℓ] ℚ_[ℓ] _ _
  have hCR := rationalPadicCharacterCongr_naturality EK cA cG hconj ℓ
  let : ConnectedSpace ↑(Limits.pullback b (A.left ↘ Spec (.of k))) := by
    change ConnectedSpace ↑(Limits.pullback b (A.hom ≫ f))
    infer_instance
  let K : V ≃ₗ[ℚ_[ℓ]]
      TensorProduct ℤ_[ℓ] ℚ_[ℓ]
        (Additive (πA.toMonoidHom.ker →ₜ* Multiplicative ℤ_[ℓ])) :=
    rationalConstantFieldKernelCharacterEquiv k L A.left y ℓ
  refine ⟨K.trans CR, g, hg, ?_, ?_⟩
  · exact (arithmeticFundamentalGroupHom_pointed_comp k L A.hom f a
      (xi ≫ Limits.pullback.snd b f) hy gA).trans hgA
  · intro z
    have hz : K (Φ z) =
        (padicCharacterPullback ℓ cA).baseChange ℚ_[ℓ] (K z) := hFrob z
    have hn := LinearMap.congr_fun hCR (K z)
    change CR ((padicCharacterPullback ℓ cA).baseChange ℚ_[ℓ] (K z)) =
      (padicCharacterPullback ℓ cG).baseChange ℚ_[ℓ] (CR (K z)) at hn
    exact (congrArg CR hz).trans hn

end EtaleFundamentalGroups.Cohomology

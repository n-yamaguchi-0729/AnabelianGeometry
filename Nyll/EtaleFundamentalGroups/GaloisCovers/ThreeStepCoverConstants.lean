/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.GeometricFiber.ArithmeticFieldExtensionConjugacy
public import Nyll.EtaleFundamentalGroups.GaloisCovers.OpenSubgroupFundamentalGroup
public import Nyll.EtaleFundamentalGroups.GaloisCovers.FullConstantCompactification
public import Nyll.EtaleFundamentalGroups.GaloisCovers.PullbackComponent
public import Nyll.ProCGroups.Abelian.ArithmeticThreeStepCovers
public import Nyll.GaloisCohomology.Topology.FiniteExtensionGalois
public import Nyll.EtaleFundamentalGroups.GeometricFiber.CanonicalPointedMaps
public import Nyll.EtaleFundamentalGroups.FiniteEtale.Integral
public import Nyll.SchemeTheory.FunctionFields.StructureMorphism

/-!
# Full constants of covers matched by a marked three-step isomorphism

The original arithmetic image of a geometrically connected cover over its
full constant field is the scalar-restriction image of that field's Galois
group. Matched subgroups of the geometric three-step quotient have the same
original arithmetic image. Galois correspondence therefore identifies the
actual constant subfields in the chosen common separable closure.
-/

@[expose] public section

noncomputable section

open CategoryTheory
open ProCGroups.Abelian.MixedAbelianProSigma

namespace AlgebraicGeometry.FiniteEtale

universe u

variable (k E₁ E₂ κ : Type u)
  [Field k] [Finite k] [Field E₁] [Field E₂] [Field κ]
  [Algebra k E₁] [Algebra k E₂] [Algebra E₁ κ] [Algebra E₂ κ] [Algebra k κ]
  [tower₁ : IsScalarTower k E₁ κ] [tower₂ : IsScalarTower k E₂ κ]
  [IsSepClosure k κ] [closure₁ : IsSepClosure E₁ κ] [closure₂ : IsSepClosure E₂ κ]
  {S T A B : Scheme.{u}}
  (fS : S ⟶ Spec (.of k)) (fT : T ⟶ Spec (.of k))
  (cA : A ⟶ Spec (.of E₁)) (cB : B ⟶ Spec (.of E₂))
  [connectedA : GeometricallyConnected cA] [connectedB : GeometricallyConnected cB]
  (a : A ⟶ S) (b : B ⟶ T)
  (ha : a ≫ fS = cA ≫ Spec.map (CommRingCat.ofHom (algebraMap k E₁)))
  (hb : b ≫ fT = cB ≫ Spec.map (CommRingCat.ofHom (algebraMap k E₂)))
  {Ω₁ Ω₂ : Type u} [Field Ω₁] [Field Ω₂] [IsSepClosed Ω₁] [IsSepClosed Ω₂]
  (x : Spec (.of Ω₁) ⟶ A) (y : Spec (.of Ω₂) ⟶ B)

local notation "πS" => arithmeticFundamentalGroupHom k κ fS (x ≫ a)
local notation "πT" => arithmeticFundamentalGroupHom k κ fT (y ≫ b)

include tower₁ tower₂ closure₁ closure₂ connectedA connectedB ha hb in
/-- Arbitrary actual covers matched by a full marked original group
isomorphism have identical full constants in the chosen closure. The literal
covering-group square supplies equality of scalar-restriction images;
no derived-kernel containment or equality of constant fields is assumed. -/
theorem exists_unique_fullConstantAlgEquiv_of_full_cover_square
    (e : π₁ᵉᵗ(x ≫ a) ≃ₜ* π₁ᵉᵗ(y ≫ b))
    (he : ∀ z, πT (e z) = πS z)
    (r : π₁ᵉᵗ(x) ≃ₜ* π₁ᵉᵗ(y))
    (hr : ∀ z, fundamentalGroupHom b y (r z) = e (fundamentalGroupHom a x z)) :
    ∃! θ : E₁ ≃ₐ[k] E₂, ∀ z, algebraMap E₂ κ (θ z) = algebraMap E₁ κ z := by
  let πA := arithmeticFundamentalGroupHom E₁ κ cA x
  let πB := arithmeticFundamentalGroupHom E₂ κ cB y
  have hmark (z : π₁ᵉᵗ(x)) : (πB (r z)).restrictScalars k = (πA z).restrictScalars k := by
    calc
      (πB (r z)).restrictScalars k = πT (fundamentalGroupHom b y (r z)) :=
        arithmeticFundamentalGroupHom_fieldExtension_of_finite_base k E₂ κ fT cB b hb y (r z)
      _ = πT (e (fundamentalGroupHom a x z)) := congrArg πT (hr z)
      _ = πS (fundamentalGroupHom a x z) := he _
      _ = (πA z).restrictScalars k :=
        (arithmeticFundamentalGroupHom_fieldExtension_of_finite_base k E₁ κ fS cA a ha x z).symm
  apply GaloisCohomology.exists_unique_algEquiv_of_galoisRestrictScalars_range_eq k E₁ κ E₂
  apply Subgroup.ext
  intro σ
  constructor
  · rintro ⟨τ, rfl⟩
    obtain ⟨z, hz⟩ := arithmeticFundamentalGroupHom_surjective E₁ κ cA x τ
    exact ⟨πB (r z), (hmark z).trans
      (congrArg (fun γ : Gal(κ/E₁) => γ.restrictScalars k) hz)⟩
  · rintro ⟨τ, rfl⟩
    obtain ⟨z, hz⟩ := arithmeticFundamentalGroupHom_surjective E₂ κ cB y τ
    refine ⟨πA (r.symm z), ?_⟩
    exact (hmark (r.symm z)).symm.trans
      (congrArg (fun γ : Gal(κ/E₂) => γ.restrictScalars k)
        ((congrArg πB (r.apply_symm_apply z)).trans hz))

include tower₁ tower₂ closure₁ closure₂ connectedA connectedB ha hb in
/-- Actual covers matched in the original marked three-step quotient have
canonically identical full constant fields inside the chosen closure. Both
arithmetic-image equalities follow from the native covering maps and geometric
connectedness; no equality of images or constants is an input. -/
theorem exists_unique_fullConstantAlgEquiv_of_threeStep_cover_inclusions :
    let πS' : π₁ᵉᵗ(x ≫ a) →ₜ* Gal(κ/k) := arithmeticFundamentalGroupHom k κ fS (x ≫ a)
    let πT' : π₁ᵉᵗ(y ≫ b) →ₜ* Gal(κ/k) := arithmeticFundamentalGroupHom k κ fT (y ≫ b)
    ∀ (e : ArithmeticThreeStepQuotient πS'.toMonoidHom.ker ≃ₜ*
        ArithmeticThreeStepQuotient πT'.toMonoidHom.ker)
      (_ : ∀ z : ArithmeticThreeStepQuotient πS'.toMonoidHom.ker,
        arithmeticThreeStepProjection (P := π₁ᵉᵗ(y ≫ b)) (Γ := Gal(κ/k)) πT' (e z) =
          arithmeticThreeStepProjection (P := π₁ᵉᵗ(x ≫ a)) (Γ := Gal(κ/k)) πS' z)
      (H : OpenSubgroup (ArithmeticThreeStepQuotient πS'.toMonoidHom.ker))
      (eA : π₁ᵉᵗ(x) ≃ₜ* threeStepCoverPreimage
        (P := π₁ᵉᵗ(x ≫ a)) (Γ := Gal(κ/k)) πS' H)
      (eB : π₁ᵉᵗ(y) ≃ₜ* threeStepCoverPreimage
        (P := π₁ᵉᵗ(y ≫ b)) (Γ := Gal(κ/k)) πT'
          (transportThreeStepCover (P := π₁ᵉᵗ(x ≫ a)) (Q := π₁ᵉᵗ(y ≫ b))
            (Γ := Gal(κ/k)) πS' πT' e H))
      (_ : ∀ z : π₁ᵉᵗ(x), (eA z : π₁ᵉᵗ(x ≫ a)) = fundamentalGroupHom a x z)
      (_ : ∀ z : π₁ᵉᵗ(y), (eB z : π₁ᵉᵗ(y ≫ b)) = fundamentalGroupHom b y z),
      ∃! θ : E₁ ≃ₐ[k] E₂, ∀ z, algebraMap E₂ κ (θ z) = algebraMap E₁ κ z := by
  intro πS' πT' e he H eA eB heA heB
  let πA := arithmeticFundamentalGroupHom E₁ κ cA x
  let πB := arithmeticFundamentalGroupHom E₂ κ cB y
  let H₂ := transportThreeStepCover πS' πT' e H
  have hA (z : π₁ᵉᵗ(x)) :
      threeStepCoverOriginalProjection πS' H (eA z) = (πA z).restrictScalars k := by
    change πS' (eA z : π₁ᵉᵗ(x ≫ a)) = _
    rw [heA z]
    exact (arithmeticFundamentalGroupHom_fieldExtension_of_finite_base
      k E₁ κ fS cA a ha x z).symm
  have hB (z : π₁ᵉᵗ(y)) :
      threeStepCoverOriginalProjection πT' H₂ (eB z) = (πB z).restrictScalars k := by
    change πT' (eB z : π₁ᵉᵗ(y ≫ b)) = _
    rw [heB z]
    exact (arithmeticFundamentalGroupHom_fieldExtension_of_finite_base
      k E₂ κ fT cB b hb y z).symm
  have hrA : (threeStepCoverOriginalProjection πS' H).toMonoidHom.range =
      (AlgEquiv.restrictScalarsHom k : Gal(κ/E₁) →* Gal(κ/k)).range := by
    ext σ
    constructor
    · rintro ⟨z, rfl⟩
      refine ⟨πA (eA.symm z), ?_⟩
      exact (hA (eA.symm z)).symm.trans (congrArg _ (eA.apply_symm_apply z))
    · rintro ⟨σ, rfl⟩
      obtain ⟨z, hz⟩ := arithmeticFundamentalGroupHom_surjective E₁ κ cA x σ
      exact ⟨eA z, (hA z).trans (congrArg (fun τ : Gal(κ/E₁) => τ.restrictScalars k) hz)⟩
  have hrB : (threeStepCoverOriginalProjection πT' H₂).toMonoidHom.range =
      (AlgEquiv.restrictScalarsHom k : Gal(κ/E₂) →* Gal(κ/k)).range := by
    ext σ
    constructor
    · rintro ⟨z, rfl⟩
      refine ⟨πB (eB.symm z), ?_⟩
      exact (hB (eB.symm z)).symm.trans (congrArg _ (eB.apply_symm_apply z))
    · rintro ⟨σ, rfl⟩
      obtain ⟨z, hz⟩ := arithmeticFundamentalGroupHom_surjective E₂ κ cB y σ
      exact ⟨eB z, (hB z).trans (congrArg (fun τ : Gal(κ/E₂) => τ.restrictScalars k) hz)⟩
  apply GaloisCohomology.exists_unique_algEquiv_of_galoisRestrictScalars_range_eq k E₁ κ E₂
  exact hrA.symm.trans ((threeStepCoverOriginalProjection_range_eq πS' πT' e he H).trans hrB)

open EtaleFundamentalGroups in
/-- An original normal open subgroup constructs its actual pointed Galois
cover, its unchanged normalization compactification, and the full constant
field embedded in the prescribed closure. This realizes a transported
three-step subgroup without supplying a target curve or a constant model. -/
theorem exists_galoisCover_fullConstants_of_normalSubgroup_of_perfectField
    (K L F : Type) [Field K] [PerfectField K] [Field L] [IsAlgClosed L]
    [Algebra K L] [Field F] [Algebra K F]
    (M : AlgebraicCurve.CurveModel K F) {V : Scheme}
    [IsIntegral V] [IsNormalIntegral V] [IsLocallyNoetherian V]
    (j : V ⟶ M.C) [IsOpenImmersion j] [QuasiCompact j] [QuasiSeparated j]
    {Ω : Type} [Field Ω] [IsSepClosed Ω] (xi : Spec (.of Ω) ⟶ V)
    (N : OpenSubgroup π₁ᵉᵗ(xi)) [N.toSubgroup.Normal] :
    ∃ (W : FiniteEtale V) (_ : CategoryTheory.PreGaloisCategory.IsGalois W)
      (z : Spec (.of Ω) ⟶ W.left) (hz : z ≫ W.hom = xi)
      (eW : π₁ᵉᵗ(z) ≃ₜ* N),
      (∀ g, (eW g : π₁ᵉᵗ(xi)) = pointedFundamentalGroupHom W.hom z xi hz g) ∧
      let _ : IsIntegral W.left :=
        EtaleFundamentalGroups.isIntegral_left_of_isConnected_finiteEtale W
      let cW : W.left ⟶ Spec (.of K) :=
        (show W.left ⟶ V from W.hom) ≫ j ≫ M.toBase
      let _ : Algebra K W.left.functionField := (AlgebraicCurve.baseToFunctionField cW).toAlgebra
      let E := algebraicClosure K W.left.functionField
      let q := connectedCoverGenericComposite W ≫ j
      let i := connectedCoverCompactificationInclusion j W
      Module.Finite K E ∧ ∃ (cE : q.normalization ⟶ Spec (.of E)) (_ : E →ₐ[K] L),
        cE ≫ Spec.map (CommRingCat.ofHom (algebraMap K E)) =
          q.fromNormalization ≫ M.toBase ∧
        IsProper cE ∧ SmoothOfRelativeDimension 1 cE ∧ GeometricallyIntegral cE ∧
        SmoothOfRelativeDimension 1 (i ≫ cE) ∧ GeometricallyIntegral (i ≫ cE) ∧
        (i ≫ cE) ≫ Spec.map (CommRingCat.ofHom (algebraMap K E)) = cW ∧
        q.toNormalization ≫ cE =
          Spec.map (CommRingCat.ofHom (algebraMap E W.left.functionField)) := by
  obtain ⟨W, hW, z, hz, eW, heW⟩ :=
    exists_connectedCover_lift_fundamentalGroup_equiv_openSubgroup xi N
  have : ConnectedSpace W.left := hW
  have : CategoryTheory.PreGaloisCategory.IsConnected W :=
    isConnected_of_connectedSpace_left W
  let w := (fiberObjEquivHom xi W).symm (Over.homMk z hz)
  have hstab : MulAction.stabilizer π₁ᵉᵗ(xi) w = N.toSubgroup :=
    liftedFiberPoint_stabilizer_eq_of_groupEquiv xi W z hz N.toSubgroup eW heW
  have hnormal : (MulAction.stabilizer π₁ᵉᵗ(xi) w).Normal := by
    rw [hstab]
    infer_instance
  have hGalois : CategoryTheory.PreGaloisCategory.IsGalois W :=
    isGalois_of_stabilizer_normal (fiber xi) W w hnormal
  refine ⟨W, hGalois, z, hz, eW,
    fun g => (heW g).trans (pointedFundamentalGroupHom_apply W.hom z xi hz g).symm, ?_⟩
  intro hIntegral cW coeff E q i
  obtain ⟨hE, cE, hcE, hp, hs, hg, hos, hog, hob, hgen⟩ :=
    connectedCoverCompactification_exists_fullConstants_structure_of_perfectField M j W
  let σ : E →ₐ[K] L := IsAlgClosed.lift
  exact ⟨hE, cE, σ,
    hcE, hp, hs, hg, hos, hog, hob, hgen⟩

/-- The pointed normal cover over a finite base has a finite full constant field. -/
theorem exists_galoisCover_fullConstants_of_normalSubgroup
    (K L F : Type) [Field K] [Finite K] [Field L] [IsAlgClosed L]
    [Algebra K L] [Field F] [Algebra K F]
    (M : AlgebraicCurve.CurveModel K F) {V : Scheme}
    [IsIntegral V] [IsNormalIntegral V] [IsLocallyNoetherian V]
    (j : V ⟶ M.C) [IsOpenImmersion j] [QuasiCompact j] [QuasiSeparated j]
    {Ω : Type} [Field Ω] [IsSepClosed Ω] (xi : Spec (.of Ω) ⟶ V)
    (N : OpenSubgroup π₁ᵉᵗ(xi)) [N.toSubgroup.Normal] :
    ∃ (W : FiniteEtale V) (_ : CategoryTheory.PreGaloisCategory.IsGalois W)
      (z : Spec (.of Ω) ⟶ W.left) (hz : z ≫ W.hom = xi)
      (eW : π₁ᵉᵗ(z) ≃ₜ* N),
      (∀ g, (eW g : π₁ᵉᵗ(xi)) = pointedFundamentalGroupHom W.hom z xi hz g) ∧
      let _ : IsIntegral W.left :=
        EtaleFundamentalGroups.isIntegral_left_of_isConnected_finiteEtale W
      let cW : W.left ⟶ Spec (.of K) :=
        (show W.left ⟶ V from W.hom) ≫ j ≫ M.toBase
      let _ : Algebra K W.left.functionField := (AlgebraicCurve.baseToFunctionField cW).toAlgebra
      let E := algebraicClosure K W.left.functionField
      let q := connectedCoverGenericComposite W ≫ j
      let i := connectedCoverCompactificationInclusion j W
      Finite E ∧ ∃ (cE : q.normalization ⟶ Spec (.of E)) (_ : E →ₐ[K] L),
        cE ≫ Spec.map (CommRingCat.ofHom (algebraMap K E)) =
          q.fromNormalization ≫ M.toBase ∧
        IsProper cE ∧ SmoothOfRelativeDimension 1 cE ∧ GeometricallyIntegral cE ∧
        SmoothOfRelativeDimension 1 (i ≫ cE) ∧ GeometricallyIntegral (i ≫ cE) ∧
        (i ≫ cE) ≫ Spec.map (CommRingCat.ofHom (algebraMap K E)) = cW ∧
        q.toNormalization ≫ cE =
          Spec.map (CommRingCat.ofHom (algebraMap E W.left.functionField)) := by
  obtain ⟨W, hW, z, hz, eW, heW, hModel⟩ :=
    exists_galoisCover_fullConstants_of_normalSubgroup_of_perfectField K L F M j xi N
  refine ⟨W, hW, z, hz, eW, heW, ?_⟩
  intro hWIntegral cW algW E q i
  obtain ⟨hE, h⟩ := hModel
  let : Module.Finite K E := hE
  exact ⟨Module.finite_of_finite K, h⟩


end AlgebraicGeometry.FiniteEtale

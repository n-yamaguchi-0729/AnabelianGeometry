/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.BoundaryInertia.MetabelianCuspMarking
public import Nyll.AnabelianGeometry.WeightFiltration.BoundaryInertia.MetabelianCuspCoefficientAction
public import Nyll.AnabelianGeometry.WeightFiltration.BoundaryInertia.MetabelianCoverCuspOrbits
public import Nyll.AnabelianGeometry.WeightFiltration.CoefficientGeometricCoverAction
public import Nyll.AnabelianGeometry.CuspidalInertia.CoverCuspCoefficientAction

/-! # Arithmetic and geometric actions on the actual cover cusps -/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open CategoryTheory.PreGaloisCategory
open IsDedekindDomain
open AlgebraicGeometry.SmoothProperCurve AlgebraicCurve SchemeTheory NeronModelInfra
open EtaleFundamentalGroups EtaleFundamentalGroups.Inertia
open ProCGroups ProCGroups.Abelian ProCGroups.ProC ProCGroups.Completion
open ProCGroups.FiniteGeneration ProCGroups.FiniteStepSolvableQuotients
open AnabelianGeometry.CuspidalInertia AnabelianGeometry.GeometricFundamentalGroup
open scoped Pointwise
open KummerTheory

namespace AnabelianGeometry.WeightFiltration

attribute [local instance]
  placeBaseAmbientAlgebra placeBaseAmbientTower placeConstantAmbientTower
  proCResidualCore_isClosed residualQuotient_totallyDisconnectedSpace

attribute [local instance] Place.instIsDedekindDomainIntegralClosureAt
  Place.instIsTorsionFreeSubtypeMemValuationSubringToValuationSubringIntegralClosureAt
  Place.instFiniteSubtypeMemValuationSubringToValuationSubringIntegralClosureAt
  normalizationInertiaImageAction normalizationCommAlgGaloisAction

variable
    (k κ : Type) [Field k] [CharZero k] [Field.FG k]
    [Field κ] [CharZero κ] [IsAlgClosed κ] [Algebra k κ] [IsSepClosure k κ]
    {C X : Scheme} [IsIntegral C] [IsIntegral X]
    [CompactSpace X] [QuasiSeparatedSpace X]
    (c : C ⟶ Spec (.of k)) [IsProper c] [SmoothOfRelativeDimension 1 c] [GeometricallyIntegral c]
    (i : X ⟶ C) [IsOpenImmersion i]
    [IsIntegral (pullback (specMap k κ) (i ≫ c) : Scheme)]
    [IsNormalIntegral (pullback (specMap k κ) (i ≫ c) : Scheme)]
    [IsLocallyNoetherian (pullback (specMap k κ) (i ≫ c) : Scheme)]
    [ConnectedSpace (pullback (specMap k κ) (i ≫ c) : Scheme)]
    [CompactSpace (pullback (specMap k κ) (i ≫ c) : Scheme)]
    [Algebra κ (pullback (specMap k κ) (i ≫ c) : Scheme).functionField]
    [IsCurveOver κ (pullback (specMap k κ) (i ≫ c) : Scheme).functionField]
    [Algebra.EssFiniteType κ (pullback (specMap k κ) (i ≫ c) : Scheme).functionField]
    {Ω : Type} [Field Ω] [IsSepClosed Ω] [IsAlgClosed Ω]
    [Algebra (pullback (specMap k κ) (i ≫ c) : Scheme).functionField Ω]
    [IsSepClosure (pullback (specMap k κ) (i ≫ c) : Scheme).functionField Ω]
    [Algebra κ Ω] [Algebra k Ω] [IsScalarTower k κ Ω]
    [IsScalarTower κ (pullback (specMap k κ) (i ≫ c) : Scheme).functionField Ω]
    (M : CurveModel κ (pullback (specMap k κ) (i ≫ c) : Scheme).functionField)
    (Miso : M.C ≅ pullback c (specMap k κ))
    (hMiso : Miso.hom ≫ pullback.snd c (specMap k κ) = M.toBase)
    (j : (pullback (specMap k κ) (i ≫ c) : Scheme) ⟶ M.C) [IsOpenImmersion j]
    [QuasiCompact j] [QuasiSeparated j] (hj : DenseRange j)
    (hfield : algebraMap (pullback (specMap k κ) (i ≫ c) : Scheme).functionField
      (pullback (specMap k κ) (i ≫ c) : Scheme).functionField =
       (j.functionFieldMap hj).comp M.ffEquiv.toRingHom)
    (hproj : j ≫ Miso.hom ≫ pullback.fst c (specMap k κ) =
      pullback.snd (specMap k κ) (i ≫ c) ≫ i)
    (hbase : j ≫ M.toBase = pullback.fst (specMap k κ) (i ≫ c))
    (Q : ∀ s : M.openBoundaryPlaces j,
      Ideal (normalizationCommAlgCat s.val.toValuationSubring Ω))
    [∀ s, (Q s).IsMaximal]
    (p : ℕ) [Fact p.Prime]

local notation "Y" => (pullback (specMap k κ) (i ≫ c) : Scheme)
local notation "ξY" => Scheme.genericExtensionMorphism Y Ω
local notation "u" => pullback.snd (specMap k κ) (i ≫ c)
local notation "Δ" => π₁ᵉᵗ(ξY)
local notation "P" => Δ ⧸ proCResidualCore (FiniteGroupClass.pGroup p) Δ
local notation "Gₘ" => MaxSolvQuot P 2
local notation "q" => arithmeticFundamentalGroupHom k κ (i ≫ c) (ξY ≫ u)
local notation "r" => arithmeticProPMetabelianProjection p q
local notation "e" => geometricProPMetabelianKernelEquiv k κ X (i ≫ c) ξY p
local notation "π" => (ContinuousMonoidHom.quotientMk
  (proCResidualCore (FiniteGroupClass.pGroup p) Δ))
private local instance coverCuspActionGeometricTDS : TotallyDisconnectedSpace Gₘ :=
  ProCGroups.totallyDisconnectedSpace_quotient_closedNormal
    (topDerivedTop P 2) (topDerivedTop_isClosedInst (G := P) (m := 2))

private local instance coverCuspActionKernelTDS : TotallyDisconnectedSpace (r).toMonoidHom.ker :=
  (e).toHomeomorph.totallyDisconnectedSpace

private local instance coverCuspActionKernelCompact : CompactSpace (r).toMonoidHom.ker :=
  (e).toHomeomorph.compactSpace

local notation "hG" => proPMetabelian_hasPGroupOpenNormalBasis p Δ
local notation "hP" => HasOpenNormalBasisInClass.of_surjective
  (FiniteGroupClass.pGroup_formation p) hG (ContinuousMonoidHom.toContinuousMonoidHom e)
    (ContinuousMulEquiv.surjective e)

local notation "I" => criterionCuspKernel k κ c i M j hj hfield Q p

local notation "A" => ArithmeticProPMetabelianQuotient p q
local notation "K" => MonoidHom.ker (ContinuousMonoidHom.toMonoidHom r)
local notation "m" => MonoidHom.comp (MulEquiv.toMonoidHom (ContinuousMulEquiv.toMulEquiv e))
  (ContinuousMonoidHom.toMonoidHom (proPMetabelianMk p Δ))
local notation "β" => arithmeticProPMetabelianMk p q
local notation "q₀" => MonoidHom.comp (ContinuousMonoidHom.toMonoidHom (fundamentalGroupHom u ξY))
  (absoluteGenericGaloisToFundamentalGroup Y Ω)
local notation "b₀" => MonoidHom.comp (ContinuousMonoidHom.toMonoidHom β) q₀

/-- A single source automorphism acting on both embedded fields and on
the retained group of a pointed cover. -/
private structure CoverCoefficientSource
    {κ F L Ω E Γ : Type*} [Field κ] [Field F] [Field L] [Field Ω]
    [Algebra κ F] [Algebra κ L] [Algebra F Ω] [Algebra L Ω]
    [Group E] [Group Γ] (projection : E →* Γ) (H : Subgroup E)
    (geometric : Gal(Ω/F) →* projection.ker)
    (σ : Γ) (s : κ ≃+* κ) (θF : F ≃+* F) (θL : L ≃+* L) where
  onBase : SemilinearAut κ F
  onCover : SemilinearAut κ L
  absolute : Ω ≃+* Ω
  commutesBase : ∀ z : F,
    absolute (algebraMap F Ω z) = algebraMap F Ω (SemilinearAut.toRingAut onBase z)
  commutesCover : ∀ z : L,
    absolute (algebraMap L Ω z) = algebraMap L Ω (SemilinearAut.toRingAut onCover z)
  lift : H
  baseField : SemilinearAut.toRingAut onBase = θF
  coverCoefficient : SemilinearAut.baseAut onCover = s
  coverField : SemilinearAut.toRingAut onCover = θL
  label : projection lift = σ
  conjugation : ∀ ρ : Gal(Ω/F),
    let ρ' := semilinearGaloisConjugateEquiv
      (SemilinearAut.toRingAut onBase) absolute commutesBase ρ
    (geometric ρ' : E) = (lift : E) * (geometric ρ : E) * (lift : E)⁻¹

omit [Field.FG k] [CharZero κ] [IsIntegral C] [IsProper c] [SmoothOfRelativeDimension 1 c]
  [CompactSpace Y] [IsCurveOver κ (Y).functionField]
  [Algebra.EssFiniteType κ (Y).functionField] [IsAlgClosed Ω] in
/-- A coefficient lift at the actual arithmetic cover point gives the
same conjugation on its retained geometric subgroup and on its covering field. -/
private theorem exists_coverCusp_retainedCoefficientSource
    (hconst : ξY ≫ pullback.fst (specMap k κ) (i ≫ c) = ξ κ Ω)
    (hactual : (ξY ≫ u) ≫ (i ≫ c) = ξ k Ω)
    (halign : fieldFiberExtensionIso k κ Ω ≪≫ (eqToIso (congrArg fiber hactual)).symm =
      ((nonempty_fiber_iso ((ξY ≫ u) ≫ (i ≫ c)) (ξ k κ)).some).symm)
    (H : Subgroup A)
    (V : FiniteEtale X) [IsConnected (coefficientGeometricCover (κ := κ) (i ≫ c) V)]
    (w : (fiber ξY).obj (coefficientGeometricCover (κ := κ) (i ≫ c) V)) :
    let W := coefficientGeometricCover (κ := κ) (i ≫ c) V
    let w₀ := cartesianCoverFiberEquiv u ξY V W
      (coefficientGeometricCoverIso (κ := κ) (i ≫ c) V) w
    ∀ (_hV : MulAction.stabilizer π₁ᵉᵗ(ξY ≫ u) w₀ = H.comap (β).toMonoidHom),
    let hInt : IsIntegral W.left := isIntegral_left_of_isConnected_finiteEtale W
    let : IsIntegral (pullback (specMap k κ) (V.hom ≫ (i ≫ c)) : Scheme) := hInt
    let F := (Y).functionField
    let L := W.left.functionField
    let : Algebra F L := finiteEtaleFunctionFieldAlgebra W
    let g := fiberObjEquivHom ξY W w
    let f := finiteEtaleGenericHomFunctionFieldAlgHom W g
    let : Algebra L Ω := f.toRingHom.toAlgebra
    let : IsScalarTower F L Ω := IsScalarTower.of_algebraMap_eq'
      (RingHom.ext fun a => (f.commutes a).symm)
    let : Algebra κ L := ((algebraMap F L).comp (algebraMap κ F)).toAlgebra
    let : IsScalarTower κ F L := IsScalarTower.of_algebraMap_eq' rfl
    let qF := absoluteGenericGaloisToFundamentalGroup Y Ω
    let q' := (m).comp qF
    ∀ σ : Gal(κ/k),
    let θF : F ≃+* F :=
      (coefficientBaseChangeIso k κ (i ≫ c) σ).hom.functionFieldRingEquivOfIsOpenImmersion
    let θL : L ≃+* L := (coefficientBaseChangeIso k κ (V.hom ≫ (i ≫ c))
      σ).hom.functionFieldRingEquivOfIsOpenImmersion
    Nonempty (CoverCoefficientSource (κ := κ) (F := F) (L := L) (Ω := Ω)
      (r).toMonoidHom H q' σ σ.toRingEquiv θF θL) := by
  intro W w₀ hV hInt hInt' F L fFL g f fLO hFLO fκL hκFL qF q' σ θF θL
  have hq' (x : Gal(Ω/F)) : (q' x : A) = b₀ x :=
    geometricProPMetabelianKernelEquiv_apply_mk k κ X (i ≫ c) ξY p (qF x)
  let : IsScalarTower κ L Ω := IsScalarTower.to₁₃₄ κ F L Ω
  obtain ⟨a, ha, ha', haκ, γ, hγ, hγσ, hγconj⟩ :=
    exists_coefficientGeometricCover_stabilizerSource k κ Ω (i ≫ c) V w σ hconst hactual halign
  let gF := semilinearAut_of_coefficientSource (L := F) σ.toRingEquiv θF a ha haκ
  let gL := semilinearAut_of_coefficientSource (L := L) σ.toRingEquiv θL a ha' haκ
  have hbH : β γ ∈ H := by
    have hh := hV.le hγ
    exact hh
  let b : H := ⟨β γ, hbH⟩
  have hbσ : r (b : A) = σ := (arithmeticProPMetabelianProjection_mk p q γ).trans hγσ
  have hcomp (ρ : Gal(Ω/F)) :
      (q' (semilinearGaloisConjugateEquiv (SemilinearAut.toRingAut gF) a ha ρ) : A) =
        (b : A) * (q' ρ : A) * (b : A)⁻¹ := by
    let ψ := semilinearGaloisConjugateEquiv θF a ha
    have hβ : β (γ * q₀ ρ * γ⁻¹) = β γ * b₀ ρ * (β γ)⁻¹ := by
      change β (γ * q₀ ρ * γ⁻¹) = β γ * β (q₀ ρ) * (β γ)⁻¹
      simp only [map_mul, map_inv]
    calc
      (q' (ψ ρ) : A) = b₀ (ψ ρ) := hq' _
      _ = β (γ * q₀ ρ * γ⁻¹) := congrArg β (hγconj ρ)
      _ = β γ * b₀ ρ * (β γ)⁻¹ := hβ
      _ = (b : A) * (q' ρ : A) * (b : A)⁻¹ :=
        congrArg (fun x : A => β γ * x * (β γ)⁻¹) (hq' ρ).symm
  exact ⟨⟨gF, gL, a, ha, ha', b, rfl, rfl, rfl, hbσ, hcomp⟩⟩

omit [CharZero k] [Field.FG k] [CharZero κ] [IsSepClosure k κ] [IsIntegral C]
  [CompactSpace X] [QuasiSeparatedSpace X] [IsProper c] [SmoothOfRelativeDimension 1 c]
  [IsNormalIntegral Y] [IsLocallyNoetherian Y] [ConnectedSpace Y] [CompactSpace Y]
  [IsCurveOver κ (Y).functionField] [Algebra.EssFiniteType κ (Y).functionField]
  [QuasiCompact j] [QuasiSeparated j] in
include hj hfield hproj hbase hMiso in
private theorem markedCusp_coefficient_closed_boundary
    (σ : Gal(κ/k)) (gF : SemilinearAut κ (Y).functionField)
    (hgF : ∀ z, SemilinearAut.toRingAut gF z =
      (coefficientBaseChangeIso k κ (i ≫ c) σ).hom.functionFieldRingEquivOfIsOpenImmersion z)
    (s : M.openBoundaryPlaces j) : ∃ w : M.openBoundaryPlaces j, w.val = gF • s.val := by
  let F := (Y).functionField
  let hrange := marked_model_range_eq_coefficient_preimage (specMap k κ) c i Miso j
    ((congrArg (j ≫ ·) hMiso).trans hbase) hproj
  let Jb := FiniteField.geometricBoundaryPointEquiv_openBoundaryPlaces c M Miso hMiso i j hrange
  obtain ⟨g₀, _, hf₀, hp₀⟩ :=
    marked_cusp_coefficient_action k κ c i M Miso hMiso j hj hfield hproj hbase σ
  have hfg (z : F) : SemilinearAut.toRingAut g₀ z = SemilinearAut.toRingAut gF z :=
    (hf₀ z).symm.trans (hgF z).symm
  have he (v : Place κ F) : g₀ • v = gF • v := by
    apply Place.ext
    apply (ValuationSubring.toSubring_injective)
    change v.toValuationSubring.toSubring.map (SemilinearAut.toRingAut g₀).toRingHom =
      v.toValuationSubring.toSubring.map (SemilinearAut.toRingAut gF).toRingHom
    exact congrArg (fun f : F →+* F => v.toValuationSubring.toSubring.map f) (RingHom.ext hfg)
  let : MulAction Gal(κ/k) (FiniteField.GeometricBoundaryPoint k κ c i) :=
    FiniteField.geometricBoundaryAction k κ c i
  let x := Jb.symm s
  refine ⟨Jb (σ • x), (hp₀ x).trans ?_⟩
  exact (congrArg (fun z => g₀ • z.val) (Jb.apply_symm_apply s)).trans (he s.val)

include hj hfield hproj hbase hMiso in
/-- The normalization prime coordinates determine the coefficient action on
the cover. The same source lift acts on the original arithmetic fibre. -/
theorem metabelian_marked_coverCusp_coefficientAction
    (hthree : 3 ≤ Nat.card (M.openBoundaryPlaces j))
    (hconst : ξY ≫ pullback.fst (specMap k κ) (i ≫ c) = ξ κ Ω)
    (hactual : (ξY ≫ u) ≫ (i ≫ c) = ξ k Ω)
    (halign : fieldFiberExtensionIso k κ Ω ≪≫ (eqToIso (congrArg fiber hactual)).symm =
      ((nonempty_fiber_iso ((ξY ≫ u) ≫ (i ≫ c)) (ξ k κ)).some).symm)
    (H : Subgroup A)
    (V : FiniteEtale X) [IsConnected (coefficientGeometricCover (κ := κ) (i ≫ c) V)]
    (w : (fiber ξY).obj (coefficientGeometricCover (κ := κ) (i ≫ c) V))
    (hH : Function.Surjective ((r).toMonoidHom.comp H.subtype)) :
    let W := coefficientGeometricCover (κ := κ) (i ≫ c) V
    let w₀ := cartesianCoverFiberEquiv u ξY V W
      (coefficientGeometricCoverIso (κ := κ) (i ≫ c) V) w
    ∀ (_hV : MulAction.stabilizer π₁ᵉᵗ(ξY ≫ u) w₀ = H.comap (β).toMonoidHom),
    let J := fun s : M.openBoundaryPlaces j => (I s).toSubgroup
    let T := arithmeticCuspLifts K (fun s => (J s).map (K).subtype)
    let hT := metabelian_marked_cuspLifts_conj k κ c i M Miso hMiso j hj hfield
      hproj hbase Q p hthree hconst hactual halign
    let : MulAction A T := arithmeticCuspLiftAction K _ hT
    let : MulAction H T := MulAction.compHom T H.subtype
    let qH := (r).toMonoidHom.comp H.subtype
    let O := MulAction.orbitRel.Quotient qH.ker T
    let : MulAction Gal(κ/k) O := cuspOrbitGaloisAction qH hH
    let hInt : IsIntegral W.left := isIntegral_left_of_isConnected_finiteEtale W
    let : IsIntegral (pullback (specMap k κ) (V.hom ≫ (i ≫ c)) : Scheme) := hInt
    let F := (Y).functionField
    let L := W.left.functionField
    let : Algebra F L := finiteEtaleFunctionFieldAlgebra W
    let : FiniteDimensional F L := finiteDimensional_functionField_of_finiteEtale_isConnected W
    let : Algebra.IsSeparable F L := isSeparable_functionField_of_finiteEtale_isConnected W
    let g := fiberObjEquivHom ξY W w
    let f := finiteEtaleGenericHomFunctionFieldAlgHom W g
    let : Algebra L Ω := f.toRingHom.toAlgebra
    let : IsScalarTower F L Ω := IsScalarTower.of_algebraMap_eq'
      (RingHom.ext fun a => (f.commutes a).symm)
    let : Algebra κ L := ((algebraMap F L).comp (algebraMap κ F)).toAlgebra
    let : IsScalarTower κ F L := IsScalarTower.of_algebraMap_eq' rfl
    let t := arithmeticCuspMark K J
    let eq := coverCuspKernelOrbitEquiv (r).toMonoidHom H (T := T)
    let qF := absoluteGenericGaloisToFundamentalGroup Y Ω
    ∀ B : MulAction.orbitRel.Quotient (H.subgroupOf K) T → Place κ L,
      (∀ (s : M.openBoundaryPlaces j) (γ : Gal(Ω/F)),
        ∃ Z : HeightOneSpectrum (Place.integralClosureAt L s.val),
          B (Quotient.mk (MulAction.orbitRel (H.subgroupOf K) T) (m (qF γ) • t s)) =
            Place.placeOfPrime Z ∧
          Z.asIdeal = absoluteNormalizationPrimeContraction
            («A» := s.val.toValuationSubring) (L := L) (Omega := Ω)
            (γ • (show Ideal (integralClosure s.val.toValuationSubring Ω) from Q s))) →
      ∀ σ : Gal(κ/k), ∃ θ : SemilinearAut κ L, SemilinearAut.baseAut θ = σ.toRingEquiv ∧
        SemilinearAut.toRingAut θ = (coefficientBaseChangeIso k κ (V.hom ≫ (i ≫ c))
          σ).hom.functionFieldRingEquivOfIsOpenImmersion ∧
        ∀ z : O, B (eq (σ • z)) = θ • B (eq z) := by
  intro W w₀ hV J T hT aT aH qH O gal hInt hInt' F L fFL hfin hsep g f fLO hFLO fκL hκFL
    t eq qF B hprime
  have hm (x : Δ) : (m x : A) = β (fundamentalGroupHom u ξY x) :=
    geometricProPMetabelianKernelEquiv_apply_mk k κ X (i ≫ c) ξY p x
  let q' : Gal(Ω/F) →* K := (m).comp qF
  have hsurj : Function.Surjective q' := (e).surjective.comp
    ((continuousToMaxSolvQuot_surjective P 2).comp
      ((QuotientGroup.mk'_surjective _).comp
        (absoluteGenericGaloisToFundamentalGroup_surjective Y Ω)))
  have hq' (a : Gal(Ω/F)) : (q' a : A) = b₀ a := hm (qF a)
  let S := M.openBoundaryPlaces j
  let Q₀ (s : S) : Ideal (integralClosure s.val.toValuationSubring Ω) := Q s
  let : ∀ s : S, (Q₀ s).IsMaximal := fun s => inferInstanceAs (Q s).IsMaximal
  intro σ
  let θF : F ≃+* F :=
    (coefficientBaseChangeIso k κ (i ≫ c) σ).hom.functionFieldRingEquivOfIsOpenImmersion
  let θL : L ≃+* L :=
    (coefficientBaseChangeIso k κ (V.hom ≫ (i ≫ c)) σ).hom.functionFieldRingEquivOfIsOpenImmersion
  have hsrc : Nonempty (CoverCoefficientSource (κ := κ) (F := F) (L := L) (Ω := Ω)
      (r).toMonoidHom H q' σ σ.toRingEquiv θF θL) :=
    exists_coverCusp_retainedCoefficientSource (Ω := Ω) k κ c i p hconst hactual halign H V w hV σ
  let source := Classical.choice hsrc
  have hplace (s : S) : ∃ w : S, w.val = source.onBase • s.val :=
    markedCusp_coefficient_closed_boundary k κ c i M Miso hMiso j hj hfield
      hproj hbase σ source.onBase (DFunLike.congr_fun source.baseField) s
  refine ⟨source.onCover, source.coverCoefficient, source.coverField, ?_⟩
  exact coverCuspOrbit_place_coefficient_action (κ := κ) (F := F) (L := L) (Ω := Ω)
    (E := A) (Γ := Gal(κ/k)) (S := S)
    (r).toMonoidHom H J hT q' hsurj b₀ (MonoidHom.ext hq') source.lift σ source.label
    (fun s => s.val)
    source.onBase source.onCover source.absolute source.commutesBase source.commutesCover
    source.conjugation hplace Q₀ (criterion_cuspMark_absoluteImage k κ c i M j hj hfield Q p)
    hH B hprime

include hj hfield hproj hbase hMiso in
/-- The geometric boundary of the original pointed arithmetic cover is
the set of its geometric lift orbits. The equivalence records the original
normalization primes and the literal coefficient action on the covering field. -/
theorem metabelian_marked_exists_coverCuspAction
    (hthree : 3 ≤ Nat.card (M.openBoundaryPlaces j))
    (hconst : ξY ≫ pullback.fst (specMap k κ) (i ≫ c) = ξ κ Ω)
    (hactual : (ξY ≫ u) ≫ (i ≫ c) = ξ k Ω)
    (halign : fieldFiberExtensionIso k κ Ω ≪≫ (eqToIso (congrArg fiber hactual)).symm =
      ((nonempty_fiber_iso ((ξY ≫ u) ≫ (i ≫ c)) (ξ k κ)).some).symm)
    (H : Subgroup A)
    (V : FiniteEtale X) [IsConnected (coefficientGeometricCover (κ := κ) (i ≫ c) V)]
    (w : (fiber ξY).obj (coefficientGeometricCover (κ := κ) (i ≫ c) V))
    (hH : Function.Surjective ((r).toMonoidHom.comp H.subtype)) :
    let W := coefficientGeometricCover (κ := κ) (i ≫ c) V
    let e₀ := coefficientGeometricCoverIso (κ := κ) (i ≫ c) V
    let w₀ := cartesianCoverFiberEquiv u ξY V W e₀ w
    ∀ (_hV : MulAction.stabilizer π₁ᵉᵗ(ξY ≫ u) w₀ = H.comap (β).toMonoidHom),
    let J := fun s : M.openBoundaryPlaces j => (I s).toSubgroup
    let T := arithmeticCuspLifts K (fun s => (J s).map (K).subtype)
    let hT := metabelian_marked_cuspLifts_conj k κ c i M Miso hMiso j hj hfield
      hproj hbase Q p hthree hconst hactual halign
    let : MulAction A T := arithmeticCuspLiftAction K _ hT
    let : MulAction H T := MulAction.compHom T H.subtype
    let qH := (r).toMonoidHom.comp H.subtype
    let O := MulAction.orbitRel.Quotient qH.ker T
    let : MulAction Gal(κ/k) O := cuspOrbitGaloisAction qH hH
    let hInt : IsIntegral W.left := isIntegral_left_of_isConnected_finiteEtale W
    let : IsIntegral (pullback (specMap k κ) (V.hom ≫ (i ≫ c)) : Scheme) := hInt
    let F := (Y).functionField
    let L := W.left.functionField
    let : Algebra F L := finiteEtaleFunctionFieldAlgebra W
    let : FiniteDimensional F L := finiteDimensional_functionField_of_finiteEtale_isConnected W
    let : Algebra.IsSeparable F L := isSeparable_functionField_of_finiteEtale_isConnected W
    let g := fiberObjEquivHom ξY W w
    let f := finiteEtaleGenericHomFunctionFieldAlgHom W g
    let : Algebra L Ω := f.toRingHom.toAlgebra
    let : IsScalarTower F L Ω := IsScalarTower.of_algebraMap_eq'
      (RingHom.ext fun a => (f.commutes a).symm)
    let : Algebra κ L := ((algebraMap F L).comp (algebraMap κ F)).toAlgebra
    let : IsScalarTower κ F L := IsScalarTower.of_algebraMap_eq' rfl
    let t := arithmeticCuspMark K J
    let eq := coverCuspKernelOrbitEquiv (r).toMonoidHom H (T := T)
    let qF := absoluteGenericGaloisToFundamentalGroup Y Ω
    ∃ (N : CurveModel κ L) (d : N.C ⟶ M.C) (jW : W.left ⟶ N.C)
      (hopen : IsOpenImmersion jW),
      let : IsOpenImmersion jW := hopen
      d ≫ M.toBase = N.toBase ∧ IsFinite d ∧ jW ≫ d = W.hom ≫ j ∧
      (∀ v : Place κ L, (M.pointEquivPlace.symm (v.restrict F)).val =
        (N.pointEquivPlace.symm v).val ≫ d) ∧
      MulAction.stabilizer Δ w = (H.subgroupOf K).comap m ∧
      ∃ τ : MulAction.orbitRel.Quotient (H.subgroupOf K) T ≃ N.openBoundaryPlaces jW,
        (∀ (s : M.openBoundaryPlaces j) (x : Δ),
          (τ (Quotient.mk (MulAction.orbitRel (H.subgroupOf K) T) (m x • t s))).val.restrict F =
            s.val) ∧
        (∀ σ : Gal(κ/k), ∃ θ : SemilinearAut κ L, SemilinearAut.baseAut θ = σ.toRingEquiv ∧
          SemilinearAut.toRingAut θ = (coefficientBaseChangeIso k κ (V.hom ≫ (i ≫ c))
            σ).hom.functionFieldRingEquivOfIsOpenImmersion ∧
          ∀ z : O, (τ (eq (σ • z))).val = θ • (τ (eq z)).val) ∧
        ∀ (s : M.openBoundaryPlaces j) (γ : Gal(Ω/F)),
          ∃ Z : HeightOneSpectrum (Place.integralClosureAt L s.val),
            (τ (Quotient.mk (MulAction.orbitRel (H.subgroupOf K) T) (m (qF γ) • t s))).val =
              Place.placeOfPrime Z ∧
            Z.asIdeal = absoluteNormalizationPrimeContraction
              («A» := s.val.toValuationSubring) (L := L) (Omega := Ω)
              (γ • (show Ideal (integralClosure s.val.toValuationSubring Ω) from Q s)) := by
  intro W e₀ w₀ hV J T hT aT aH qH O gal hInt hInt' F L fFL hfin hsep g f fLO hFLO fκL hκFL t eq qF
  have hm (x : Δ) : (m x : A) = β (fundamentalGroupHom u ξY x) :=
    geometricProPMetabelianKernelEquiv_apply_mk k κ X (i ≫ c) ξY p x
  have hW : MulAction.stabilizer Δ w = (H.subgroupOf K).comap m := by
    have hh := cartesianCoverFiberEquiv_stabilizer u ξY V W e₀ w
    have hpre : MulAction.stabilizer Δ w =
        (MulAction.stabilizer π₁ᵉᵗ(ξY ≫ u) w₀).comap (fundamentalGroupHom u ξY).toMonoidHom :=
      hh
    rw [hV] at hpre
    refine hpre.trans (Subgroup.ext fun x => ?_)
    change β (fundamentalGroupHom u ξY x) ∈ H ↔ (m x : A) ∈ H
    rw [hm]
  have hmodel := metabelian_marked_exists_coverCuspOrbitEquiv (Ω := Ω)
    k κ c i M Miso hMiso j hj hfield hproj hbase Q p hthree hconst hactual halign H W w hW
  dsimp only at hmodel
  obtain ⟨N, d, jW, hopen, hd, hfinite, hcomm, hpoints, τ, hp, hprime⟩ := hmodel
  let : IsOpenImmersion jW := hopen
  let B (z : MulAction.orbitRel.Quotient (H.subgroupOf K) T) : Place κ L := (τ z).val
  have hact := metabelian_marked_coverCusp_coefficientAction (Ω := Ω)
    k κ c i M Miso hMiso j hj hfield hproj hbase Q p hthree hconst hactual halign
    H V w hH hV B hprime
  exact ⟨N, d, jW, hopen, hd, hfinite, hcomm, hpoints, hW, τ, hp, hact, hprime⟩

end AnabelianGeometry.WeightFiltration

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.CoverComparison.AlignedFiniteCoverMarkings
public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.GeometricKernel.HyperbolicCurveKernel
public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.Descent.HyperbolicGeometricFaithfulness
public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.Descent.DescendedCoverAbelianAgreement
public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.CoverComparison.FullGeometricDeckRealization
public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.CoverComparison.FullMatchedGeometricAction
public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.CoverComparison.GaloisPointProjectedConjugacy
public import Nyll.AnabelianGeometry.GrothendieckConjecture.Full.FinitelyGenerated.CoverAbelianRealization
public import Nyll.AnabelianGeometry.GrothendieckConjecture.MStep.NumberField.ThreeStep.AffineCurves.NumberFieldThreeStepActionInjectivity
public import Nyll.EtaleFundamentalGroups.GaloisCovers.FullMatchedCoverPointedGroup
public import Nyll.EtaleFundamentalGroups.GaloisCovers.GeometricCoverQuotientLabels
public import Nyll.EtaleFundamentalGroups.GeometricFiber.CoverPointStabilizerAfterPath

/-! # Finite conjugacy on matched full covers over finitely generated fields -/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.PreGaloisCategory
open AlgebraicGeometry AlgebraicGeometry.SmoothProperCurve AlgebraicGeometry.FiniteEtale
open EtaleFundamentalGroups EtaleFundamentalGroups.Tame
open AnabelianGeometry.FiniteField AnabelianGeometry.WeightFiltration
open ProCGroups ProCGroups.Abelian ProCGroups.Abelian.MixedAbelianProSigma

namespace AnabelianGeometry.ArithmeticIsomorphisms

open ProCGroups.ProC

variable
    (k E K : Type) [Field k] [Field E] [CharZero E] [Field.FG E]
    [Field K] [CharZero K] [IsAlgClosed K]
    [Algebra k E] [Algebra E K] [Algebra k K] [IsScalarTower k E K]
    [IsSepClosure k K] [IsSepClosure E K]
    [IsFiniteEtale (Spec.algebraMap k E)]

variable
    {C D X Y CA CB : Scheme} [IsIntegral CA]
    [IsIntegral X] [IsIntegral Y] [IsNormalIntegral X] [IsNormalIntegral Y]
    [CompactSpace X] [QuasiSeparatedSpace X] [CompactSpace Y] [QuasiSeparatedSpace Y]
    (c : C ⟶ Spec (.of k)) (d : D ⟶ Spec (.of k))
    [IsProper d] [SmoothOfRelativeDimension 1 c] [SmoothOfRelativeDimension 1 d]
    [GeometricallyIntegral c] [GeometricallyIntegral d]
    (j : X ⟶ C) (i : Y ⟶ D) [IsOpenImmersion j] [IsOpenImmersion i]

variable
    (A : FiniteEtale X) (B : FiniteEtale Y) [IsGalois A] [IsGalois B]
    [IsIntegral A.left] [IsIntegral B.left]
    [CompactSpace A.left] [QuasiSeparatedSpace A.left]
    [CompactSpace B.left] [QuasiSeparatedSpace B.left]
    (cA : CA ⟶ Spec (.of E)) (cB : CB ⟶ Spec (.of E))
    [IsProper cA] [IsProper cB]
    [SmoothOfRelativeDimension 1 cA] [SmoothOfRelativeDimension 1 cB]
    [GeometricallyIntegral cA] [GeometricallyIntegral cB]
    (jA : A.left ⟶ CA) (jB : B.left ⟶ CB) [IsOpenImmersion jA] [IsOpenImmersion jB]
    (hA : A.hom ≫ j ≫ c = (jA ≫ cA) ≫ Spec.algebraMap k E)
    (hB : B.hom ≫ i ≫ d = (jB ≫ cB) ≫ Spec.algebraMap k E)
    (hHyperA : 0 < 2 * (SmoothProperCurve.geometricGenus E cA : ℤ) - 2 +
      (Nat.card (GeometricBoundaryPoint E K cA jA) : ℤ))

local notation "b" => Spec.algebraMap k K
local notation "e" => Spec.algebraMap E K
local notation "f" => j ≫ c
local notation "g" => i ≫ d
local notation "fA" => jA ≫ cA
local notation "gB" => jB ≫ cB

include hA hB hHyperA in
/-- The reconstructed geometric isomorphism on matched covers descends to
their original curves and gives one conjugating element for every source
geometric element in the specified ambient arithmetic finite quotient. -/
theorem exists_geometricIso_of_hyperbolic_matchedFullCovers :
    let U := (pullback b f : Scheme)
    let V := (pullback b g : Scheme)
    let UA := (pullback e fA : Scheme)
    let VB := (pullback e gB : Scheme)
    let hIntU : IsIntegral U := originalGeometricOpen_isIntegral k K c j
    let hIntV : IsIntegral V := originalGeometricOpen_isIntegral k K d i
    let hIntUA : IsIntegral UA := originalGeometricOpen_isIntegral E K cA jA
    let hIntVB : IsIntegral VB := originalGeometricOpen_isIntegral E K cB jB
    let M := tameGenericMarking k K f
    let N := tameGenericMarking k K g
    let MA := tameGenericMarking E K fA
    let NB := tameGenericMarking E K gB
    let Ω := SeparableClosure X.functionField
    let Λ := SeparableClosure Y.functionField
    let ΩA := SeparableClosure A.left.functionField
    let ΛB := SeparableClosure B.left.functionField
    let _ : IrreducibleSpace U := @irreducibleSpace_of_isIntegral U hIntU
    let _ : IrreducibleSpace V := @irreducibleSpace_of_isIntegral V hIntV
    let _ : IrreducibleSpace UA := @irreducibleSpace_of_isIntegral UA hIntUA
    let _ : IrreducibleSpace VB := @irreducibleSpace_of_isIntegral VB hIntVB
    let _ : Algebra U.functionField Ω := M.fieldAlgebra
    let _ : Algebra V.functionField Λ := N.fieldAlgebra
    let _ : Algebra UA.functionField ΩA := MA.fieldAlgebra
    let _ : Algebra VB.functionField ΛB := NB.fieldAlgebra
    let x := U.genericExtensionMorphism Ω
    let y := V.genericExtensionMorphism Λ
    let xA := UA.genericExtensionMorphism ΩA
    let yB := VB.genericExtensionMorphism ΛB
    let x₀ := x ≫ pullback.snd b f
    let y₀ := y ≫ pullback.snd b g
    let _a₀ := xA ≫ pullback.snd e fA
    let _b₀ := yB ≫ pullback.snd e gB
    let p := arithmeticFundamentalGroupHom k K f x₀
    let q := arithmeticFundamentalGroupHom k K g y₀
    ∀ (Φ : π₁ᵉᵗ(x₀) ≃ₜ* π₁ᵉᵗ(y₀)) (_hΦ : ∀ z, q (Φ z) = p z)
      (ΦG : π₁ᵉᵗ(x) ≃ₜ* π₁ᵉᵗ(y)),
    (∀ z, fundamentalGroupHom (pullback.snd b g) y (ΦG z) =
      Φ (fundamentalGroupHom (pullback.snd b f) x z)) →
    ∀ (w : (fiber x₀).obj A) (v : (fiber y₀).obj B),
    MulAction.stabilizer π₁ᵉᵗ(y₀) v =
      (MulAction.stabilizer π₁ᵉᵗ(x₀) w).comap Φ.symm.toMonoidHom →
    ∀ (N₀ : OpenNormalSubgroup π₁ᵉᵗ(y₀)),
    MulAction.stabilizer π₁ᵉᵗ(y₀) v ≤ N₀.toSubgroup →
    let proj := ((ProCGroups.ProC.OpenNormalSubgroup.quotientProj N₀).comp
      (fundamentalGroupHom (pullback.snd b g) y)).toMonoidHom
    ∃ (J : U ≅ V) (_hJ : J.hom ≫ pullback.fst b g = pullback.fst b f),
      (∀ tJ : fiber (x ≫ J.hom) ≅ fiber y,
        geometricAbelianMap x y J.hom tJ =
          ContinuousMonoidHom.ofClass (TopologicalAbelianization.congr ΦG)) ∧
      ∀ tJ : fiber (x ≫ J.hom) ≅ fiber y, ∃ c₀ : π₁ᵉᵗ(y),
        ∀ z : π₁ᵉᵗ(x), proj (tJ.conjAut (fundamentalGroupHom J.hom x z)) =
          proj (c₀ * ΦG z * c₀⁻¹) := by
  intro U V UA VB hU hV hUA hVB M N MA NB Ω Λ ΩA ΛB
    hIrrU hIrrV hIrrUA hIrrVB hΩ hΛ hΩA hΛB x y xA yB x₀ y₀ a₀ b₀ p q
    Φ hΦ ΦG hΦG w v hStab N₀ hN₀ proj
  let : IsFiniteEtale A.hom := A.prop
  let : IsFiniteEtale B.hom := B.prop
  let : Surjective A.hom := IsFiniteEtale.surjective (show A.left ⟶ X from A.hom)
  let : Surjective B.hom := IsFiniteEtale.surjective (show B.left ⟶ Y from B.hom)
  let : IsNormalIntegral A.left := isNormalIntegral_left_of_isConnected_finiteEtale A
  let : IsNormalIntegral B.left := isNormalIntegral_left_of_isConnected_finiteEtale B
  let : SmoothOfRelativeDimension 1 f := smoothOfRelativeDimension_comp 0 1 j c
  let : SmoothOfRelativeDimension 1 g := smoothOfRelativeDimension_comp 0 1 i d
  let : Smooth (pullback.fst b f) := MorphismProperty.of_isPullback (P := @Smooth)
    (IsPullback.of_hasPullback b f).flip (SmoothOfRelativeDimension.smooth 1 f)
  let : Smooth (pullback.fst b g) := MorphismProperty.of_isPullback (P := @Smooth)
    (IsPullback.of_hasPullback b g).flip (SmoothOfRelativeDimension.smooth 1 g)
  let : IsNormalIntegral U := Smooth.isNormalIntegral_of_isIntegral (pullback.fst b f)
  let : IsNormalIntegral V := Smooth.isNormalIntegral_of_isIntegral (pullback.fst b g)
  let : CompactSpace UA := QuasiCompact.compactSpace_of_compactSpace (pullback.snd e fA)
  obtain ⟨u, hu, s, t, huSq, huK, hpA, huGeom⟩ :=
    exists_alignedFiniteCover_paths_at_projectedPoints k E K f fA A.hom hA M MA
      x₀ a₀ M.overOriginal MA.overOriginal
  obtain ⟨v', hv', s', t', hvSq, hvK, hqB, hvGeom⟩ :=
    exists_alignedFiniteCover_paths_at_projectedPoints k E K g gB B.hom hB N NB
      y₀ b₀ N.overOriginal NB.overOriginal
  let i₁ := (continuousConjAut s).toMulEquiv.toMonoidHom.comp
    (fundamentalGroupHom A.hom a₀).toMonoidHom
  let i₂ := (continuousConjAut s').toMulEquiv.toMonoidHom.comp
    (fundamentalGroupHom B.hom b₀).toMonoidHom
  let jX := (fundamentalGroupHom (pullback.snd b f) x).toMonoidHom
  let jY := (fundamentalGroupHom (pullback.snd b g) y).toMonoidHom
  let j₁ := (fundamentalGroupHom (pullback.snd e fA) xA).toMonoidHom
  let j₂ := (fundamentalGroupHom (pullback.snd e gB) yB).toMonoidHom
  obtain ⟨r, hr⟩ := exists_fullGroupEquiv_of_matchedNormalCoverPaths A B
    x₀ y₀ a₀ b₀ s s' w v Φ hStab
  have huGeom' : i₁.comp j₁ = jX.comp
      ((continuousConjAut t).toMonoidHom.comp (fundamentalGroupHom u xA).toMonoidHom) :=
    MonoidHom.ext huGeom
  have hvGeom' : i₂.comp j₂ = jY.comp
      ((continuousConjAut t').toMonoidHom.comp (fundamentalGroupHom v' yB).toMonoidHom) :=
    MonoidHom.ext hvGeom
  obtain ⟨hE, rG, hrG, hSquare⟩ := exists_fullGeometricCoverEquiv_of_alignedSquare
    k E K f g fA gB x y xA yB u v' t t' i₁ i₂ Φ r ΦG hpA hqB huGeom hvGeom hΦ hΦG hr
  obtain ⟨I, hI, tI, hIAb⟩ :=
    exists_finitelyGeneratedIso_realizing_fullGeometricAbelianization_of_hyperbolic
      E K cA cB jA jB hHyperA r rG hE hrG
  let Ibar := coefficientBaseChangeSchemeIso e fA gB I hI
  let H₁₀ := MulAction.stabilizer π₁ᵉᵗ(x₀) w
  let H₂₀ := MulAction.stabilizer π₁ᵉᵗ(y₀) v
  let : H₁₀.Normal := stabilizer_normal_of_isGalois (fiber x₀) A w
  let : H₂₀.Normal := stabilizer_normal_of_isGalois (fiber y₀) B v
  obtain ⟨e₁, he₁⟩ := exists_normalCoverGroupEquiv_of_fiberIso x₀ A w H₁₀ rfl a₀ s
  obtain ⟨e₂, he₂⟩ := exists_normalCoverGroupEquiv_of_fiberIso y₀ B v H₂₀ rfl b₀ s'
  have hRange₁ : i₁.range = H₁₀ := by
    have hi₁ : i₁ = H₁₀.subtype.comp e₁.toMonoidHom := MonoidHom.ext fun z => (he₁ z).symm
    rw [hi₁, MonoidHom.range_comp, MonoidHom.range_eq_top.mpr e₁.surjective, Subgroup.map_top,
      Subgroup.range_subtype]
  have hRange₂ : i₂.range = H₂₀ := by
    have hi₂ : i₂ = H₂₀.subtype.comp e₂.toMonoidHom := MonoidHom.ext fun z => (he₂ z).symm
    rw [hi₂, MonoidHom.range_comp, MonoidHom.range_eq_top.mpr e₂.surjective, Subgroup.map_top,
      Subgroup.range_subtype]
  let pA := arithmeticFundamentalGroupHom E K fA a₀
  let qB := arithmeticFundamentalGroupHom E K gB b₀
  let ρ : Gal(K/E) →* Gal(K/k) := AlgEquiv.restrictScalarsHom k
  have hρ : Function.Injective ρ := AlgEquiv.restrictScalars_injective k
  have exactX := arithmetic_exactSequence_of_isSepClosure k K X f x
  have exactY := arithmetic_exactSequence_of_isSepClosure k K Y g y
  have exactA := arithmetic_exactSequence_of_isSepClosure E K A.left fA xA
  have exactB := arithmetic_exactSequence_of_isSepClosure E K B.left gB yB
  let m₁ := (continuousConjAut t).toMonoidHom.comp (fundamentalGroupHom u xA).toMonoidHom
  let m₂ := (continuousConjAut t').toMonoidHom.comp (fundamentalGroupHom v' yB).toMonoidHom
  have huRange : m₁.range = H₁₀.comap jX :=
    (geometricCover_range_eq_comap m₁ j₁ jX i₁ pA.toMonoidHom p.toMonoidHom ρ
      exactX.1 hρ exactA.2.2.symm exactX.2.2.symm huGeom' (MonoidHom.ext hpA)).trans
      (congrArg (Subgroup.comap jX) hRange₁)
  have hvRange : m₂.range = H₂₀.comap jY :=
    (geometricCover_range_eq_comap m₂ j₂ jY i₂ qB.toMonoidHom q.toMonoidHom ρ
      exactY.1 hρ exactB.2.2.symm exactY.2.2.symm hvGeom' (MonoidHom.ext hqB)).trans
      (congrArg (Subgroup.comap jY) hRange₂)
  let W : FiniteEtale U := FiniteEtale.mk u
  let Z : FiniteEtale V := FiniteEtale.mk v'
  let a := liftedFiberPointOverComposite W xA
  let a' := liftedFiberPointOverComposite Z yB
  let v₀ := t'.hom.app Z a'
  have hStabA : MulAction.stabilizer π₁ᵉᵗ(x) (t.hom.app W a) = H₁₀.comap jX := by
    exact (stabilizer_range_of_cover_path W xA x t).trans huRange
  have hStabB : MulAction.stabilizer π₁ᵉᵗ(y) v₀ = H₂₀.comap jY := by
    exact (stabilizer_range_of_cover_path Z yB y t').trans hvRange
  let : ConnectedSpace W.left := inferInstanceAs (ConnectedSpace UA)
  let : ConnectedSpace Z.left := inferInstanceAs (ConnectedSpace VB)
  let : IsConnected W := isConnected_of_connectedSpace_left W
  let : IsConnected Z := isConnected_of_connectedSpace_left Z
  let : IsGalois W := isGalois_of_stabilizer_normal (fiber x) W _
    (hStabA ▸ (inferInstance : (H₁₀.comap jX).Normal))
  let : IsGalois Z := isGalois_of_stabilizer_normal (fiber y) Z _
    (hStabB ▸ (inferInstance : (H₂₀.comap jY).Normal))
  let : Surjective W.hom := IsFiniteEtale.surjective u
  let : Surjective Z.hom := IsFiniteEtale.surjective v'
  have hIbarK : Ibar.hom ≫ Z.hom ≫ pullback.fst b g = W.hom ≫ pullback.fst b f := by
    change Ibar.hom ≫ v' ≫ pullback.fst b g = u ≫ pullback.fst b f
    rw [hvK, huK, coefficientBaseChangeSchemeIso_fst]
  have hFaith (J L : W.left ≅ Z.left)
      (hJ : J.hom ≫ Z.hom ≫ pullback.fst b g = W.hom ≫ pullback.fst b f)
      (hL : L.hom ≫ Z.hom ≫ pullback.fst b g = W.hom ≫ pullback.fst b f) :
      ∀ (tJ : fiber (xA ≫ J.hom) ≅ fiber yB) (tL : fiber (xA ≫ L.hom) ≅ fiber yB),
        geometricAbelianMap xA yB J.hom tJ = geometricAbelianMap xA yB L.hom tL → J = L := by
    rw [show Z.hom ≫ pullback.fst b g = pullback.fst e gB from hvK,
      show W.hom ≫ pullback.fst b f = pullback.fst e fA from huK] at hJ hL
    let : IsSepClosure UA.functionField ΩA := MA.geometricClosure
    exact fun tJ tL h =>
      coefficientSchemeIso_eq_of_geometricAbelianAction_eq_of_hyperbolic
        cA jA (pullback.fst e gB) yB J L hJ hL tJ tL hHyperA h
  have hCoverAb (z : π₁ᵉᵗ(xA)) :
      geometricAbelianMap xA yB Ibar.hom tI (TopologicalAbelianization.mk _ z) =
        TopologicalAbelianization.mk _ (rG z) :=
    (DFunLike.congr_fun hIAb _).trans (TopologicalAbelianization.congr_apply_mk rG z)
  obtain ⟨J, hJ, hComm, hPoints⟩ := exists_descendedGeometricIso_with_fullIntertwiningPoint
    K (pullback.fst b f) (pullback.fst b g) W Z x y xA yB t t' Ibar hIbarK
    tI hFaith ΦG rG hSquare hCoverAb
  let F := ContinuousMonoidHom.ofClass (TopologicalAbelianization.congr ΦG)
  have hComp : (geometricAbelianMap yB y v' t').comp (geometricAbelianMap xA yB Ibar.hom tI) =
      F.comp (geometricAbelianMap xA x u t) := by
    apply TopologicalAbelianization.hom_ext
    intro z
    change geometricAbelianMap yB y v' t'
        (geometricAbelianMap xA yB Ibar.hom tI (TopologicalAbelianization.mk _ z)) =
      F (TopologicalAbelianization.mk _ (t.conjAut (fundamentalGroupHom u xA z)))
    rw [hCoverAb]
    change TopologicalAbelianization.mk _ (t'.conjAut (fundamentalGroupHom v' yB (rG z))) =
      TopologicalAbelianization.congr ΦG
        (TopologicalAbelianization.mk _ (t.conjAut (fundamentalGroupHom u xA z)))
    rw [TopologicalAbelianization.congr_apply_mk, hSquare]
  let : IsMulTorsionFree (TopologicalAbelianization π₁ᵉᵗ(y)) :=
    isMulTorsionFree_geometricAbelianization_of_openImmersion k K d i y
  have hKernel : MulAction.stabilizer π₁ᵉᵗ(y) v₀ ≤ proj.ker := by
    intro z hz
    have hz' : z ∈ H₂₀.comap jY := hStabB ▸ hz
    exact ProCGroups.ProC.OpenNormalSubgroup.quotientProj_eq_one_iff.mpr (hN₀ hz')
  refine ⟨J, hJ, fun tJ => geometricAbelianMap_eq_of_descendedCoverSquare W Z x y xA yB
    Ibar J hComm t t' tI tJ F hComp, fun tJ => ?_⟩
  let τ := pullbackFiberIso J.hom x ≪≫ tJ
  obtain ⟨point, hpoint⟩ := hPoints τ
  exact exists_projected_conjugator_of_galoisCover_intertwiningPoint y Z v₀ point ΦG
    (fun z => tJ.conjAut (fundamentalGroupHom J.hom x z)) proj hKernel hpoint

end AnabelianGeometry.ArithmeticIsomorphisms

module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AnabelianGeometry.WeightFiltration.MarkedModels.PointedRationalModelGeometricPreimage
public import Nyll.AnabelianGeometry.WeightFiltration.GeometricModelPointedSquare
public import Nyll.AnabelianGeometry.CuspidalInertia.ArithmeticMetabelianCuspAction

/-! # The original geometric inclusion in the fixed finite-model comparison -/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open AlgebraicGeometry.ProjSpace ProCGroups ProCGroups.ProC
open AnabelianGeometry.ArithmeticIsomorphisms AnabelianGeometry.FiniteField.ArithmeticSection

namespace AnabelianGeometry.WeightFiltration

attribute [local instance] MvPolynomial.gradedAlgebra Polynomial.algebra

local instance compactModelInclusionKernel
    {P Γ : Type*} [Group P] [TopologicalSpace P] [CompactSpace P]
    [Group Γ] [TopologicalSpace Γ] [T2Space Γ] (q : P →ₜ* Γ) :
    CompactSpace q.toMonoidHom.ker :=
  (ContinuousMonoidHom.isClosed_ker q).isClosedEmbedding_subtypeVal.compactSpace

private theorem pointedProjection_at_matched_point
    {Y U X : Scheme} {Ω : Type} [Field Ω] [IsSepClosed Ω]
    (i : Y ⟶ U) (p : U ⟶ X) (y : Spec (.of Ω) ⟶ Y) (u : Spec (.of Ω) ⟶ U)
    (h : y ≫ i = u) (hp : (y ≫ i) ≫ p = u ≫ p) (z : π₁ᵉᵗ(y)) :
    pointedFundamentalGroupHom p (y ≫ i) (u ≫ p) hp (fundamentalGroupHom i y z) =
      fundamentalGroupHom p u (pointedFundamentalGroupHom i y u h z) := by
  have h₁ := DFunLike.congr_fun
    (pointedFundamentalGroupHom_comp i p y (y ≫ i) (u ≫ p) rfl hp) z
  have h₂ := DFunLike.congr_fun (pointedFundamentalGroupHom_comp i p y u (u ≫ p) h rfl) z
  exact h₁.trans h₂.symm

/-- The fixed pointed model comparison intertwines the two geometric
inclusions, with the correction of the native constant-cover comparison. -/
theorem pointedRationalModelPreimage_geometricInclusion_mk
    (k κ : Type) [Field k] [Field κ] [IsSepClosed κ] [Algebra k κ] [IsSepClosure k κ]
    (E : IntermediateField k κ) [FiniteDimensional k E] [Infinite E] [hSepE : IsSepClosure E κ]
    [hFE : IsFiniteEtale (Spec.map (CommRingCat.ofHom (algebraMap k E)))]
    (ell : ℕ) [Fact ell.Prime]
    {X : Scheme} [hX : ConnectedSpace X]
    (f : X ⟶ Spec (.of k)) [hGeom : GeometricallyConnected f]
    (s : Finset (Projectivization E (E × E)))
    (J : ((AlgebraicGeometry.FiniteEtale.pullback f).obj (originalConstantFieldCover k E)).left ≅
      (rationalConfigurationOpen s : Scheme))
    (hJ : J.hom ≫ ((rationalConfigurationOpen s).ι ≫ π E 1) =
      Limits.pullback.fst (originalConstantFieldCover k E).hom f)
    {Ω : Type} [Field Ω] [IsSepClosed Ω]
    [Algebra (originalFieldGeometricScheme E κ s).functionField Ω]
    [ConnectedSpace ↑(Limits.pullback (Spec.map (CommRingCat.ofHom (algebraMap E κ)))
      (Limits.pullback.fst (originalConstantFieldCover k E).hom f))]
    [ConnectedSpace ↑(Limits.pullback (Spec.map (CommRingCat.ofHom (algebraMap k κ))) f)] :
    let c := Limits.pullback.fst (originalConstantFieldCover k E).hom f
    let φ := Spec.map (CommRingCat.ofHom (algebraMap E κ))
    let ψ := Spec.map (CommRingCat.ofHom (algebraMap k κ))
    let U := Limits.pullback ψ f
    let g := (rationalConfigurationOpen s).ι ≫ π E 1
    let xM := rationalConfigurationArithmeticBasePoint E κ s Ω
    let v := (originalFieldGeometricScheme E κ s).genericExtensionMorphism Ω
    let T := geometricConstantCoverIso k E κ f
    let Jκ := rationalModelGeometricIso k E κ f s J hJ
    let B := T.symm ≪≫ Jκ
    ∀ (u : Spec (.of Ω) ⟶ U) (y : Spec (.of Ω) ⟶ Limits.pullback φ c)
      (_hyU : y ≫ T.hom = u) (_hyV : y ≫ Jκ.hom = v) (huv : u ≫ B.hom = v),
    let xi := u ≫ Limits.pullback.snd ψ f
    let xE := arithmeticConstantFieldLift k E κ f xi
    let q := arithmeticFundamentalGroupHom k κ f xi
    let qM := arithmeticFundamentalGroupHom E κ g xM
    let G := nativeConstantCoverFixingGroup k κ E
    let I := constantCoverGroupEquivArithmeticPreimage k κ E f xi G rfl
    let r := (nativeConstantCoverRestriction k κ E).toMonoidHom
    let D := nativeConstantCoverProPMetabelianData k κ E ell f xi
      (hSepE := hSepE) (hFE := hFE) (hX := hX) (hGeom := hGeom)
    let F := arithmeticProPMetabelianProjection ell q
    let R := (arithmeticProPMetabelianProjection ell qM).toMonoidHom
    let M := arithmeticProPMetabelianMk ell q
    let MM := arithmeticProPMetabelianMk ell qM
    ∀ (hx : xE ≫ J.hom = xM) (S : MarkedModelPreimage F R G.toSubgroup r),
      (∀ z : π₁ᵉᵗ(xE), (S.equiv (MM (pointedFundamentalGroupHom J.hom xE xM hx z))).val =
        M (D.full.correction * I z * D.full.correction⁻¹).val) →
      (y ≫ Limits.pullback.snd φ c = xE) →
      ∀ z : π₁ᵉᵗ(u),
        (S.equiv (MM (rationalConfigurationGeometricInclusion E κ s Ω
          (namedModelPointedGroupEquiv B u v huv z)))).val =
          M D.full.correction.val * M (fundamentalGroupHom (Limits.pullback.snd ψ f) u z) *
            (M D.full.correction.val)⁻¹ := by
  intro c φ ψ U g xM v T Jκ B u y hyU hyV huv xi xE q qM G I r D F R M MM hx S hS hyE z
  let pu := Limits.pullback.snd ψ f
  let pv := Limits.pullback.snd φ g
  obtain ⟨hpU, hpV, h⟩ := pointedRationalModelPreimage_geometric_mk k κ E ell f xi s J hJ
    hx S hS y hyE
  let m : π₁ᵉᵗ(u ≫ pu) → ArithmeticProPMetabelianQuotient ell q :=
    fun a => M D.full.correction.val * M a * (M D.full.correction.val)⁻¹
  let n : π₁ᵉᵗ(v ≫ pv) → ArithmeticProPMetabelianQuotient ell q :=
    fun a => (S.equiv (MM a)).val
  have hs (a : π₁ᵉᵗ(y)) :
      n (fundamentalGroupHom pv v (pointedFundamentalGroupHom Jκ.hom y v hyV a)) =
        m (fundamentalGroupHom pu u (pointedFundamentalGroupHom T.hom y u hyU a)) := by
    have hU := pointedProjection_at_matched_point T.hom pu y u hyU hpU a
    have hV := pointedProjection_at_matched_point Jκ.hom pv y v hyV hpV a
    exact (congrArg n hV).symm.trans ((h a).trans (congrArg m hU))
  exact modelPointedGroupEquiv_transport_inclusions T Jκ pu pv y u v hyU hyV huv m n hs z

/-- The native constant-cover correction in the retained quotient has the
same arithmetic label as its full-group representative. -/
theorem nativeConstantCoverProPMetabelian_correctionLabel
    (k κ : Type) [Field k] [Field κ] [IsSepClosed κ] [Algebra k κ] [IsSepClosure k κ]
    (E : IntermediateField k κ) [FiniteDimensional k E] [hSepE : IsSepClosure E κ]
    [hFE : IsFiniteEtale (Spec.map (CommRingCat.ofHom (algebraMap k E)))]
    (ell : ℕ) [Fact ell.Prime] {X : Scheme} [hX : ConnectedSpace X]
    (f : X ⟶ Spec (.of k)) [hGeom : GeometricallyConnected f]
    {Ω : Type} [Field Ω] [IsSepClosed Ω] (xi : Spec (.of Ω) ⟶ X) :
    let q := arithmeticFundamentalGroupHom k κ f xi
    let D := nativeConstantCoverProPMetabelianData k κ E ell f xi
      (hSepE := hSepE) (hFE := hFE) (hX := hX) (hGeom := hGeom)
    arithmeticProPMetabelianProjection ell q
        (arithmeticProPMetabelianMk ell q D.full.correction.val) =
      nativeConstantCoverRestriction k κ E (arithmeticConstantFieldComparisonOverE k E κ f xi) := by
  intro q D
  let G := nativeConstantCoverFixingGroup k κ E
  let a := KummerTheory.fixingSubgroupContinuousEquiv E
  let r := nativeConstantCoverRestriction k κ E
  have h : r (reparametrizedArithmetic q G a D.full.correction) = q D.full.correction.val :=
    AlgEquiv.ext fun _ => rfl
  exact (arithmeticProPMetabelianProjection_mk ell q D.full.correction.val).trans
    (h.symm.trans (congrArg r D.full.correctionLabel))

end AnabelianGeometry.WeightFiltration

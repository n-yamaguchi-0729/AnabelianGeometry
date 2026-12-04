module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AnabelianGeometry.WeightFiltration.MarkedModels.FiniteModelGeometricGroupComparison
public import Nyll.AnabelianGeometry.WeightFiltration.MarkedModels.PointedRationalModelPreimage

/-!
# The geometric representatives of the fixed finite model comparison

The same comparison used for arithmetic maps carries geometric
representatives to their exact original representatives, with the computed
constant-cover correction. The scheme projection square supplies this
comparison before passing to either quotient.
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open AlgebraicGeometry.ProjSpace ProCGroups ProCGroups.ProC
open AnabelianGeometry.ArithmeticIsomorphisms AnabelianGeometry.FiniteField.ArithmeticSection

namespace AnabelianGeometry.WeightFiltration

attribute [local instance] MvPolynomial.gradedAlgebra Polynomial.algebra

local instance compactPointedGeometricModelKernel
    {P Γ : Type*} [Group P] [TopologicalSpace P] [CompactSpace P]
    [Group Γ] [TopologicalSpace Γ] [T2Space Γ] (q : P →ₜ* Γ) :
    CompactSpace q.toMonoidHom.ker :=
  (ContinuousMonoidHom.isClosed_ker q).isClosedEmbedding_subtypeVal.compactSpace

/-- A fixed pointed model comparison transports the exact geometric
representatives through the original pointed projection square. -/
theorem pointedRationalModelPreimage_geometric_mk
    (k κ : Type) [Field k] [Field κ] [IsSepClosed κ] [Algebra k κ] [IsSepClosure k κ]
    (E : IntermediateField k κ) [FiniteDimensional k E] [Infinite E] [hSepE : IsSepClosure E κ]
    [hFE : IsFiniteEtale (Spec.map (CommRingCat.ofHom (algebraMap k E)))]
    (p : ℕ) [Fact p.Prime]
    {X : Scheme} [hX : ConnectedSpace X]
    (f : X ⟶ Spec (.of k)) [hGeom : GeometricallyConnected f]
    {Ω : Type} [Field Ω] [IsSepClosed Ω] (xi : Spec (.of Ω) ⟶ X)
    (s : Finset (Projectivization E (E × E)))
    [Algebra (originalFieldGeometricScheme E κ s).functionField Ω]
    (J : ((FiniteEtale.pullback f).obj (originalConstantFieldCover k E)).left ≅
      (rationalConfigurationOpen s : Scheme))
    (hJ : J.hom ≫ ((rationalConfigurationOpen s).ι ≫ π E 1) =
      Limits.pullback.fst (originalConstantFieldCover k E).hom f) :
    let q := arithmeticFundamentalGroupHom k κ f xi
    let fE := Limits.pullback.fst (originalConstantFieldCover k E).hom f
    let xE := arithmeticConstantFieldLift k E κ f xi
    let g := (rationalConfigurationOpen s).ι ≫ π E 1
    let xM := rationalConfigurationArithmeticBasePoint E κ s Ω
    let qM := arithmeticFundamentalGroupHom E κ g xM
    let φ := Spec.map (CommRingCat.ofHom (algebraMap E κ))
    let ψ := Spec.map (CommRingCat.ofHom (algebraMap k κ))
    let pE := Limits.pullback.snd φ fE
    let pU := Limits.pullback.snd ψ f
    let pV := Limits.pullback.snd φ g
    let T := geometricConstantCoverIso k E κ f
    let Jκ := rationalModelGeometricIso k E κ f s J hJ
    let G := nativeConstantCoverFixingGroup k κ E
    let I := constantCoverGroupEquivArithmeticPreimage k κ E f xi G rfl
    let r := (nativeConstantCoverRestriction k κ E).toMonoidHom
    let D := nativeConstantCoverProPMetabelianData k κ E p f xi
      (hSepE := hSepE) (hFE := hFE) (hX := hX) (hGeom := hGeom)
    let F := arithmeticProPMetabelianProjection p q
    let R := (arithmeticProPMetabelianProjection p qM).toMonoidHom
    let M := arithmeticProPMetabelianMk p q
    let MM := arithmeticProPMetabelianMk p qM
    ∀ (hx : xE ≫ J.hom = xM) (S : MarkedModelPreimage F R G.toSubgroup r),
      (∀ z : π₁ᵉᵗ(xE), (S.equiv (MM (pointedFundamentalGroupHom J.hom xE xM hx z))).val =
        M (D.full.correction * I z * D.full.correction⁻¹).val) →
      ∀ (y : Spec (.of Ω) ⟶ Limits.pullback φ fE) (_hyE : y ≫ pE = xE),
        ∃ (hyU : (y ≫ T.hom) ≫ pU = xi) (hyV : (y ≫ Jκ.hom) ≫ pV = xM),
        ∀ z : π₁ᵉᵗ(y),
          (S.equiv (MM (pointedFundamentalGroupHom pV (y ≫ Jκ.hom) xM hyV
              (fundamentalGroupHom Jκ.hom y z)))).val =
            M D.full.correction.val *
              M (pointedFundamentalGroupHom pU (y ≫ T.hom) xi hyU
                (fundamentalGroupHom T.hom y z)) * (M D.full.correction.val)⁻¹ := by
  intro q fE xE g xM qM φ ψ pE pU pV T Jκ G I r D F R M MM hx S hS y hyE
  let p₀ := ((FiniteEtale.pullback f).obj (originalConstantFieldCover k E)).hom
  have hxE : xE ≫ p₀ = xi := arithmeticConstantFieldLift_comp k E κ f xi
  have hTp : T.hom ≫ pU = pE ≫ p₀ := geometricConstantCoverIso_comp_curve k E κ f
  have hyU : (y ≫ T.hom) ≫ pU = xi :=
    (Category.assoc y T.hom pU).trans ((congrArg (y ≫ ·) hTp).trans
      ((Category.assoc y pE p₀).symm.trans ((congrArg (· ≫ p₀) hyE).trans hxE)))
  have hJp : Jκ.hom ≫ pV = pE ≫ J.hom := Limits.pullback.lift_snd _ _ _
  have hyV : (y ≫ Jκ.hom) ≫ pV = xM :=
    (Category.assoc _ _ _).trans ((congrArg (y ≫ ·) hJp).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ J.hom) hyE).trans hx)))
  refine ⟨hyU, hyV, ?_⟩
  intro z
  let n := pointedFundamentalGroupHom pE y xE hyE z
  have hModel :
      pointedFundamentalGroupHom pV (y ≫ Jκ.hom) xM hyV (fundamentalGroupHom Jκ.hom y z) =
        pointedFundamentalGroupHom J.hom xE xM hx n := by
    have h₁ := DFunLike.congr_fun
      (pointedFundamentalGroupHom_comp Jκ.hom pV y (y ≫ Jκ.hom) xM rfl hyV) z
    have h₂ := DFunLike.congr_fun
      (pointedFundamentalGroupHom_comp pE J.hom y xE xM hyE hx) z
    have hcomp {u v : _ ⟶ _} (h : u = v) (hu : y ≫ u = xM) (hv : y ≫ v = xM) :
        pointedFundamentalGroupHom u y xM hu z = pointedFundamentalGroupHom v y xM hv z := by
      subst v
      rfl
    exact h₁.trans ((hcomp hJp _ _).trans h₂.symm)
  have hOrig : (I n).val =
      pointedFundamentalGroupHom pU (y ≫ T.hom) xi hyU (fundamentalGroupHom T.hom y z) :=
    (constantCoverGroupEquivArithmeticPreimage_coe k κ E f xi G rfl n).trans
      (geometricConstantCoverIso_pointed_projection k E κ f y (y ≫ T.hom)
        xE xi rfl hyE hxE hyU z).symm
  refine (congrArg (fun a => (S.equiv (MM a)).val) hModel).trans ((hS n).trans ?_)
  change M (D.full.correction.val * (I n).val * D.full.correction.val⁻¹) = _
  rw [map_mul, map_mul, map_inv, hOrig]

end AnabelianGeometry.WeightFiltration

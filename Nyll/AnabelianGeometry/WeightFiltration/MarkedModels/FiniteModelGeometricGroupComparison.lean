module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AnabelianGeometry.WeightFiltration.MarkedModels.AlignedFiniteModelPoints
public import Nyll.AnabelianGeometry.WeightFiltration.MarkedModels.NativeConstantCoverGroupComparison
public import Nyll.EtaleFundamentalGroups.GeometricFiber.PointedBaseIsomorphism

/-! # The original geometric group inside the original and finite model arithmetic groups -/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open AlgebraicGeometry.ProjSpace ProCGroups AnabelianGeometry.ArithmeticIsomorphisms
open AnabelianGeometry.FiniteField.ArithmeticSection

namespace AnabelianGeometry.WeightFiltration

/-- The pointed finite-model comparison sends a representative from the same
geometric group to its original arithmetic representative. Both paths use
the precise native constant-cover and scheme point comparisons. -/
theorem finiteModel_geometric_to_arithmetic_representative
    (k κ : Type) [Field k] [Field κ] [Algebra k κ] [IsSepClosure k κ] [IsSepClosed κ]
    (E : IntermediateField k κ) [FiniteDimensional k E]
    [IsFiniteEtale (Spec.map (CommRingCat.ofHom (algebraMap k E)))]
    {X : Scheme} [ConnectedSpace X] (f : X ⟶ Spec (.of k)) [GeometricallyConnected f]
    {Ω : Type} [Field Ω] [IsSepClosed Ω] (xi : Spec (.of Ω) ⟶ X)
    (s : Finset (Projectivization E (E × E)))
    (J : pullback (Spec.map (CommRingCat.ofHom (algebraMap k E))) f ≅
      (rationalConfigurationOpen s : Scheme))
    (hJ : J.hom ≫ ((rationalConfigurationOpen s).ι ≫ π E 1) =
      pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap k E))) f) :
    let c := pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap k E))) f
    let pE := pullback.snd (Spec.map (CommRingCat.ofHom (algebraMap E κ))) c
    let pU := pullback.snd (Spec.map (CommRingCat.ofHom (algebraMap k κ))) f
    let pV := pullback.snd (Spec.map (CommRingCat.ofHom (algebraMap E κ)))
      ((rationalConfigurationOpen s).ι ≫ π E 1)
    let T := geometricConstantCoverIso k E κ f
    let Jκ := rationalModelGeometricIso k E κ f s J hJ
    let xE := arithmeticConstantFieldLift k E κ f xi
    let I := constantCoverGroupEquivArithmeticPreimage k κ E f xi
      (nativeConstantCoverFixingGroup k κ E) rfl
    ∀ (y : Spec (.of Ω) ⟶ pullback (Spec.map (CommRingCat.ofHom (algebraMap E κ))) c)
      (_hyE : y ≫ pE = xE) (hyU : (y ≫ T.hom) ≫ pU = xi),
    ∃ hv : (y ≫ Jκ.hom) ≫ pV = xE ≫ J.hom,
      ∀ a : π₁ᵉᵗ(y),
        let _hconnE : ConnectedSpace (pullback
          (Spec.map (CommRingCat.ofHom (algebraMap k E))) f : Scheme) :=
          J.hom.homeomorph.connectedSpace_iff.mpr inferInstance
        let j := namedModelPointedGroupEquiv J xE (xE ≫ J.hom) rfl
        (I (j.symm (pointedFundamentalGroupHom pV (y ≫ Jκ.hom) (xE ≫ J.hom) hv
          (fundamentalGroupHom Jκ.hom y a)))).val =
          pointedFundamentalGroupHom pU (y ≫ T.hom) xi hyU (fundamentalGroupHom T.hom y a) := by
  intro c pE pU pV T Jκ xE I y hyE hyU
  have hJp : Jκ.hom ≫ pV = pE ≫ J.hom := pullback.lift_snd _ _ _
  have hv : (y ≫ Jκ.hom) ≫ pV = xE ≫ J.hom := by
    rw [Category.assoc, hJp, ← Category.assoc, hyE]
    rfl
  refine ⟨hv, ?_⟩
  intro a hconnE j
  have hm : pointedFundamentalGroupHom pV (y ≫ Jκ.hom) (xE ≫ J.hom) hv
      (fundamentalGroupHom Jκ.hom y a) = j (pointedFundamentalGroupHom pE y xE hyE a) := by
    have h₁ := DFunLike.congr_fun (pointedFundamentalGroupHom_comp Jκ.hom pV
      y (y ≫ Jκ.hom) (xE ≫ J.hom) rfl hv) a
    have h₂ := DFunLike.congr_fun (pointedFundamentalGroupHom_comp pE J.hom
      y xE (xE ≫ J.hom) hyE rfl) a
    have hcom {r s : _ ⟶ _} (he : r = s) (hr : y ≫ r = xE ≫ J.hom)
        (hs : y ≫ s = xE ≫ J.hom) :
        pointedFundamentalGroupHom r y (xE ≫ J.hom) hr a =
          pointedFundamentalGroupHom s y (xE ≫ J.hom) hs a := by
      subst s
      rfl
    exact h₁.trans ((hcom hJp _ _).trans h₂.symm)
  rw [hm, j.symm_apply_apply]
  have hI := constantCoverGroupEquivArithmeticPreimage_coe k κ E f xi
    (nativeConstantCoverFixingGroup k κ E) rfl (pointedFundamentalGroupHom pE y xE hyE a)
  have hproj := geometricConstantCoverIso_pointed_projection k E κ f y (y ≫ T.hom) xE xi
    rfl hyE (arithmeticConstantFieldLift_comp k E κ f xi) hyU a
  exact hI.trans hproj.symm

end AnabelianGeometry.WeightFiltration

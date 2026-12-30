/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.Cohomology.AffineWittClasses
public import Nyll.SchemeTheory.FunctionFields.GenericSourceIso
public import Nyll.SchemeTheory.FunctionFields.GenericPointNaturality

/-!
# Original Witt coefficients under open restriction

The generic coefficient square commutes for an arbitrary open immersion,
not only an automorphism of one scheme. Frobenius compatibility also gives
the restriction map on the original affine Witt coefficient quotients.
The comparison with character restriction is a separate step.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace EtaleFundamentalGroups.Cohomology

universe u

/-- Restricting an original coefficient to an open subscheme commutes with
the actual isomorphism of function fields. -/
theorem affineWittGenericCoefficient_openImmersion
    {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
    (f : Y ⟶ X) [IsOpenImmersion f] (p m : ℕ) [Fact p.Prime]
    (a : TruncatedWittVector p m Γ(X, ⊤)) :
    affineWittGenericCoefficient Y p m (TruncatedWittVector.map f.appTop.hom a) =
      TruncatedWittVector.map f.functionFieldRingEquivOfIsOpenImmersion.toRingHom
        (affineWittGenericCoefficient X p m a) := by
  let qX := X.fromSpecStalk (genericPoint X)
  let qY := Y.fromSpecStalk (genericPoint Y)
  let τ := f.functionFieldRingEquivOfIsOpenImmersion
  have hd : DenseRange f := f.isOpenEmbedding.isOpenMap.denseRange_of_isPreirreducibleSpace f
  have hs : Spec.map (CommRingCat.ofHom τ.toRingHom) ≫ qX = qY ≫ f :=
    EtaleFundamentalGroups.Spec_functionFieldMap_fromSpecStalk f hd
  apply TruncatedWittVector.ext
  intro i
  simp only [affineWittGenericCoefficient, TruncatedWittVector.map_coeff, RingHom.comp_apply]
  exact (congrArg (Scheme.ΓSpecIso Y.functionField).hom
    (((ConcreteCategory.congr_hom (Scheme.Hom.comp_appTop qY f) (a.coeff i)).symm.trans
      (congrArg (fun g : Spec (.of Y.functionField) ⟶ X => g.appTop (a.coeff i)) hs.symm)).trans
        (ConcreteCategory.congr_hom
          (Scheme.Hom.comp_appTop (Spec.map (CommRingCat.ofHom τ.toRingHom)) qX)
            (a.coeff i)))).trans
    (ConcreteCategory.congr_hom
      (Scheme.ΓSpecIso_naturality (CommRingCat.ofHom τ.toRingHom)) (qX.appTop (a.coeff i)))

/-- The original pullback on sections descends through the actual
Frobenius-difference image, with no choice of a Witt representative. -/
def affineWittClassesPullback
    {X Y : Scheme} (f : Y ⟶ X) (p m : ℕ) [Fact p.Prime]
    [CharP Γ(X, ⊤) p] [CharP Γ(Y, ⊤) p] :
    AffineWittClasses X p m →+ AffineWittClasses Y p m :=
  QuotientAddGroup.map _ _ (TruncatedWittVector.map f.appTop.hom).toAddMonoidHom (by
    rintro a ⟨b, rfl⟩
    refine ⟨TruncatedWittVector.map f.appTop.hom b, ?_⟩
    change TruncatedWittVector.map (frobenius Γ(Y, ⊤) p)
        (TruncatedWittVector.map f.appTop.hom b) - TruncatedWittVector.map f.appTop.hom b =
      TruncatedWittVector.map f.appTop.hom
        (TruncatedWittVector.map (frobenius Γ(X, ⊤) p) b - b)
    rw [TruncatedWittVector.map_frobenius, map_sub])

/-- On an original coefficient class, restriction is literally the original
global-section pullback at the same Witt length. -/
theorem affineWittClassesPullback_mk
    {X Y : Scheme} (f : Y ⟶ X) (p m : ℕ) [Fact p.Prime]
    [CharP Γ(X, ⊤) p] [CharP Γ(Y, ⊤) p]
    (a : TruncatedWittVector p m Γ(X, ⊤)) :
    affineWittClassesPullback f p m (a : AffineWittClasses X p m) =
      (TruncatedWittVector.map f.appTop.hom a : AffineWittClasses Y p m) := rfl

end EtaleFundamentalGroups.Cohomology

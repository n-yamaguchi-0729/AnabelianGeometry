/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.MarkedCompleteDVRRelativePrimary

/-! # Uniqueness of the proper relative primary lift -/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.FiniteEtale AlgebraicCurve CategoryTheory Limits
open CategoryTheory.PreGaloisCategory EtaleFundamentalGroups.Tame
open ProCGroups ProCGroups.Abelian

namespace AnabelianGeometry.WeightFiltration

universe u

attribute [local instance] CurveModel.isIntegral CurveModel.isProper CurveModel.smooth
  FiniteEtale.finiteEtaleOverCategory FiniteEtale.finiteEtaleHasPullbacksAlong
  FiniteEtale.finiteEtaleIsStableUnderBaseChangeAlong

private theorem conjAut_transport
    {X : Scheme.{u}} {Ω : Type u} [Field Ω] {x y : Spec (.of Ω) ⟶ X}
    (e : x = y) (v : π₁ᵉᵗ(x)) : continuousConjAut (eqToIso (congrArg fiber e)) v = e ▸ v := by
  subst y
  rfl

/-- The closed open surjects onto the proper relative fundamental group:
its map to the proper closed fibre is surjective, and proper henselian
comparison identifies the latter with the fundamental group of the family. -/
theorem surjective_closedOpen_to_properCompleteDVR
    {R : Type} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    [IsAdicComplete (IsLocalRing.maximalIdeal R) R]
    [IsAlgClosed (IsLocalRing.ResidueField R)]
    {C U Uₛ : Scheme} [IsIntegral C] [IsIntegral U] [IsIntegral Uₛ]
    [IsLocallyNoetherian Uₛ]
    (c : C ⟶ Spec (.of R)) [IsProper c]
    {F : Type} [Field F] [Algebra (IsLocalRing.ResidueField R) F]
    (M : CurveModel (IsLocalRing.ResidueField R) F) [IsNormalIntegral M.C]
    (e : M.C ≅ Limits.pullback c (Spec.map (CommRingCat.ofHom (IsLocalRing.residue R))))
    (j : Uₛ ⟶ M.C) [IsOpenImmersion j]
    (b : Uₛ ⟶ U) (i : U ⟶ C)
    (h : b ≫ i = j ≫ e.hom ≫
      Limits.pullback.fst c (Spec.map (CommRingCat.ofHom (IsLocalRing.residue R)))) :
    let y := Uₛ.genericExtensionMorphism (SeparableClosure Uₛ.functionField)
    Function.Surjective
      ((fundamentalGroupHom i (y ≫ b)).comp (fundamentalGroupHom b y)) := by
  intro y
  let f := Limits.pullback.fst c (Spec.map (CommRingCat.ofHom (IsLocalRing.residue R)))
  let d := e.hom ≫ f
  have : (FiniteEtale.pullback f).IsEquivalence :=
    pullback_isEquivalence_closedFiber_of_isProper_of_isAdicComplete R c
  have : (FiniteEtale.pullback e.hom).IsEquivalence :=
    (MorphismProperty.Over.pullbackIso (@IsFiniteEtale) ⊤ e.symm).isEquivalence_functor
  have hd : ((FiniteEtale.pullback f) ⋙ (FiniteEtale.pullback e.hom)).IsEquivalence :=
    inferInstance
  let eq := (MorphismProperty.Over.pullbackComp (P := @IsFiniteEtale) (Q := ⊤) e.hom f).symm
  have : (FiniteEtale.pullback d).IsEquivalence :=
    @Functor.isEquivalence_of_iso _ _ _ _ _ _ eq hd
  let eD := fundamentalGroupEquivOfPullbackEquivalence d (y ≫ j)
  let : Smooth M.toBase := SmoothOfRelativeDimension.smooth 1 M.toBase
  let : IsLocallyNoetherian M.C := LocallyOfFiniteType.isLocallyNoetherian M.toBase
  have hj : Function.Surjective (fundamentalGroupHom j y) :=
    fundamentalGroupHom_surjective_of_isOpenImmersion j y
  let z := (y ≫ j) ≫ d
  have hz : (y ≫ b) ≫ i = z := by
    rw [Category.assoc, h, ← Category.assoc]
  let t := continuousConjAut (eqToIso (congrArg fiber hz))
  let u := fundamentalGroupFactorizationConjugator b i j d (b ≫ i) rfl h y z hz rfl
  let g := (fundamentalGroupHom i (y ≫ b)).comp (fundamentalGroupHom b y)
  change Function.Surjective g
  intro w
  obtain ⟨v, hv⟩ := (eD.surjective.comp hj) ((MulAut.conj u).symm (t w))
  refine ⟨v, t.injective ?_⟩
  have he : t (g v) = MulAut.conj u (eD (fundamentalGroupHom j y v)) := by
    rw [conjAut_transport hz]
    exact fundamentalGroupHom_comp_conj_of_common_composite b i j d
      (b ≫ i) rfl h y z hz rfl v
  exact he.trans ((congrArg (MulAut.conj u) hv).trans ((MulAut.conj u).apply_symm_apply (t w)))

/-- The characteristic-primary proper relative lift is uniquely
determined by its restriction to the original geometric closed open. -/
theorem existsUnique_proper_relativeTameCharacteristicPrimary
    {R : Type} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    [IsAdicComplete (IsLocalRing.maximalIdeal R) R]
    [IsAlgClosed (IsLocalRing.ResidueField R)]
    (p : ℕ) [Fact p.Prime] [CharP (IsLocalRing.ResidueField R) p]
    {C U Uₛ : Scheme} [IsIntegral C] [IsIntegral U] [IsIntegral Uₛ]
    [IsNormalIntegral Uₛ] [IsLocallyNoetherian Uₛ]
    (c : C ⟶ Spec (.of R)) [IsProper c]
    {F : Type} [Field F] [Algebra (IsLocalRing.ResidueField R) F]
    (M : CurveModel (IsLocalRing.ResidueField R) F) [IsNormalIntegral M.C]
    (e : M.C ≅ Limits.pullback c (Spec.map (CommRingCat.ofHom (IsLocalRing.residue R))))
    (j : Uₛ ⟶ M.C) [IsOpenImmersion j] [QuasiCompact j] [QuasiSeparated j]
    (b : Uₛ ⟶ U) (i : U ⟶ C)
    (h : b ≫ i = j ≫ e.hom ≫
      Limits.pullback.fst c (Spec.map (CommRingCat.ofHom (IsLocalRing.residue R)))) :
    let y := Uₛ.genericExtensionMorphism (SeparableClosure Uₛ.functionField)
    ∃! r : π₁ᵉᵗ((y ≫ b) ≫ i) →ₜ* AbelianProPQuotient p (π₁ᵗ(M.toBase, j, y)),
      ∀ v : π₁ᵉᵗ(y),
        r (fundamentalGroupHom i (y ≫ b) (fundamentalGroupHom b y v)) =
          AbelianProPQuotient.mk p _ (tameProjection M.toBase j y v) := by
  intro y
  obtain ⟨r, hr⟩ := exists_proper_relativeTameCharacteristicPrimary p c M e j b i h
  have hsurj := surjective_closedOpen_to_properCompleteDVR c M e j b i h
  refine ⟨r, hr, fun r' hr' => ?_⟩
  apply ContinuousMonoidHom.ext
  intro a
  obtain ⟨v, rfl⟩ := hsurj a
  exact (hr' v).trans (hr v).symm

end AnabelianGeometry.WeightFiltration

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.MarkedQuotients.TwoPrimeSetArithmeticPrimary
public import Nyll.AnabelianGeometry.WeightFiltration.GeometricPrimaryFunctoriality
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.ProperLocalPrimaryGalois
public import Nyll.EtaleFundamentalGroups.FiniteEtale.FiniteField.CoefficientPullback
public import Nyll.EtaleFundamentalGroups.FiniteEtale.FiniteField.ModelOverlap
public import Nyll.EtaleFundamentalGroups.GeometricFiber.ProperFieldBaseChange
public import Nyll.EtaleFundamentalGroups.Pi1.Tame.CharacteristicPrimarySpecialization

/-! # Local inertia invariance for the original descended open curve -/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.FiniteEtale AlgebraicCurve
open CategoryTheory CategoryTheory.Limits EtaleFundamentalGroups EtaleFundamentalGroups.Tame
open ProCGroups.Abelian ProCGroups.Abelian.MixedAbelianProSigma

namespace AnabelianGeometry.WeightFiltration

attribute [local instance] CurveModel.isIntegral CurveModel.isProper CurveModel.smooth

/-- The direct geometric proper fibre is the coefficient extension of the original fibre. -/
def descendedOpenProperIso
    {R E K : Type} [CommRing R] [Field E] [Field K] [Algebra E K]
    {X : Scheme} (f : X ⟶ Spec (.of R))
    (ηE : Spec (.of E) ⟶ Spec (.of R)) (η : Spec (.of K) ⟶ Spec (.of R))
    (hηE : η = Spec.algebraMap E K ≫ ηE) :
    Limits.pullback f η ≅ Limits.pullback (Spec.algebraMap E K) (Limits.pullback.snd f ηE) :=
  (fieldBaseChangeMap_isPullback f ηE η (algebraMap E K) hηE).flip.isoPullback

/-- The original open inclusion transported to the actual geometric proper fibre. -/
def descendedOpenEtaInclusion
    {R E K : Type} [CommRing R] [Field E] [Field K] [Algebra E K]
    {X U : Scheme} (f : X ⟶ Spec (.of R))
    (ηE : Spec (.of E) ⟶ Spec (.of R)) (η : Spec (.of K) ⟶ Spec (.of R))
    (hηE : η = Spec.algebraMap E K ≫ ηE) (i : U ⟶ Limits.pullback f ηE) :
    Limits.pullback (Spec.algebraMap E K) (i ≫ Limits.pullback.snd f ηE) ⟶
      Limits.pullback f η :=
  coefficientModelMap (Spec.algebraMap E K) (Limits.pullback.snd f ηE) i ≫
    (descendedOpenProperIso f ηE η hηE).inv

/-- The actual open immersion after coefficient extension and the canonical
identification of the proper geometric fibre. -/
theorem descendedOpen_isOpenImmersion
    {R E K : Type} [CommRing R] [Field E] [Field K] [Algebra E K]
    {X U : Scheme} (f : X ⟶ Spec (.of R))
    (ηE : Spec (.of E) ⟶ Spec (.of R)) (η : Spec (.of K) ⟶ Spec (.of R))
    (hηE : η = Spec.algebraMap E K ≫ ηE) (i : U ⟶ Limits.pullback f ηE)
    [IsOpenImmersion i] :
    IsOpenImmersion (descendedOpenEtaInclusion f ηE η hηE i) := by
  let b := Spec.algebraMap E K
  let c := Limits.pullback.snd f ηE
  let j := coefficientModelMap b c i
  let : IsOpenImmersion j :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback
      (P := (show MorphismProperty Scheme from @IsOpenImmersion))
      (coefficientBaseChange_isPullback b c i).flip inferInstance
  exact IsOpenImmersion.comp j (descendedOpenProperIso f ηE η hηE).inv

section DescendedOpen

variable (R : Type) [CommRing R] [HenselianLocalRing R] [IsNoetherianRing R]
  [IsAdicComplete (IsLocalRing.maximalIdeal R) R] [IsSepClosed (IsLocalRing.ResidueField R)]
  {X : Scheme} (f : X ⟶ Spec (.of R)) [IsProper f] [SmoothOfRelativeDimension 1 f]
  [GeometricallyConnected f]
  {E K Ω : Type} [Field E] [Field K] [Algebra E K] [IsSepClosure E K] [CharZero K]
  [Field Ω] [IsSepClosed Ω]
  (ηE : Spec (.of E) ⟶ Spec (.of R)) (η : Spec (.of K) ⟶ Spec (.of R))
  (hηE : η = Spec.algebraMap E K ≫ ηE)
  {U : Scheme} [CompactSpace U] [QuasiSeparatedSpace U]
  (i : U ⟶ Limits.pullback f ηE) [IsOpenImmersion i]

variable [IsIntegral (Limits.pullback (Spec.algebraMap E K) (i ≫ Limits.pullback.snd f ηE))]
  [IsIntegral (Limits.pullback f η)]
  (x : Spec (.of Ω) ⟶ Limits.pullback (Spec.algebraMap E K) (i ≫ Limits.pullback.snd f ηE))
  (p : ℕ) [Fact p.Prime]

variable {k L : Type} [Field k] [IsAlgClosed k] [Field L] [Algebra k L] [CharP k p]
  (s : Spec (.of k) ⟶ Spec (.of R)) (ι : IsLocalRing.ResidueField R →+* k)
  (hs : s = Spec.map (CommRingCat.ofHom ι) ≫ Spec.map (CommRingCat.ofHom (IsLocalRing.residue R)))
  {Us : Scheme} [IsIntegral Us] [IsNormalIntegral Us] [IsLocallyNoetherian Us]
  (M : CurveModel k L) [IsNormalIntegral M.C] (es : M.C ≅ Limits.pullback f s)
  (js : Us ⟶ M.C) [IsOpenImmersion js] [QuasiCompact js] [QuasiSeparated js]
  (ys : Spec (.of (SeparableClosure Us.functionField)) ⟶ Limits.pullback f s)
  (hys : (characteristicPrimaryGenericPoint Us ≫ js) ≫ es.hom = ys)

/-- The literal tame primary specialization is invariant for the actual
arithmetic action of every coefficient-field automorphism of a descended
open curve. The action is transported through the canonical characteristic
zero restriction on the same open geometric fibre. -/
theorem characteristicPrimarySpecialization_descendedOpen_geometricGaloisAut
    (σ : Gal(K/E))
    (path : fiber ((x ≫ descendedOpenEtaInclusion f ηE η hηE i) ≫ Limits.pullback.fst f η) ≅
      fiber (ys ≫ Limits.pullback.fst f s)) :
    let jη := descendedOpenEtaInclusion f ηE η hηE i
    let yη := x ≫ jη
    let _ : IsOpenImmersion jη := descendedOpen_isOpenImmersion f ηE η hηE i
    let tame := TwoPrimeSet.primaryCongr p
      (tameProjectionEquivOfCharZero (Limits.pullback.snd f η) jη x)
    let specialize := characteristicPrimarySpecialization R f s ι hs η jη x M es js p
      yη ys rfl hys path
    let action := (tame.symm.trans
      ((geometricPrimaryGaloisAut E K (i ≫ Limits.pullback.snd f ηE) x p σ).trans tame))
    ∀ v, specialize (action v) = specialize v := by
  intro jη yη hj tame specialize action v
  let : IsOpenImmersion jη := hj
  let baseE := Limits.pullback.snd f ηE
  let coef := Spec.algebraMap E K
  let properK := Limits.pullback coef baseE
  let I : Limits.pullback f η ≅ properK := descendedOpenProperIso f ηE η hηE
  let incK := coefficientModelMap coef baseE i
  let y : Spec (.of Ω) ⟶ properK := x ≫ incK
  let hy : y ≫ I.inv = yη := Category.assoc x incK I.inv
  let back : π₁ᵉᵗ(y) →ₜ* π₁ᵉᵗ(yη) := pointedFundamentalGroupHom I.inv y yη hy
  let op : π₁ᵉᵗ(x) →ₜ* π₁ᵉᵗ(y) := fundamentalGroupHom incK x
  let sp : π₁ᵉᵗ(yη) →ₜ* π₁ᵉᵗ(ys) :=
    properCompleteGeometricSpecializationHom R f s ι hs η yη ys path
  let J := AbelianProPQuotient.map p op
  let P := AbelianProPQuotient.map p (sp.comp back)
  let zs : Spec (.of (SeparableClosure Us.functionField)) ⟶ M.C :=
    characteristicPrimaryGenericPoint Us ≫ js
  have hp : ys ≫ es.inv = zs :=
    (congrArg (· ≫ es.inv) hys.symm).trans
      ((Category.assoc zs es.hom es.inv).trans
        ((congrArg (zs ≫ ·) es.hom_inv_id).trans (Category.comp_id zs)))
  let new := pointedFundamentalGroupHom es.inv ys zs hp
  let closed := (tameCharacteristicPrimaryCompactificationEquiv M js p).symm
  let Q := AbelianProPQuotient.map p new
  let e₀ := tameProjectionEquivOfCharZero (Limits.pullback.snd f η) jη x
  let toProper := pointedFundamentalGroupHom jη x yη rfl
  have hcomp : back.comp op = toProper :=
    pointedFundamentalGroupHom_comp incK I.inv x y yη rfl hy
  have hfactor (w : AbelianProPQuotient p (π₁ᵉᵗ(x))) :
      specialize (tame w) = closed (Q (P (J w))) := by
    obtain ⟨a, rfl⟩ := AbelianProPQuotient.surjective_mk p (π₁ᵉᵗ(x)) w
    change specialize (TwoPrimeSet.primaryCongr p e₀
      (AbelianProPQuotient.mk p (π₁ᵉᵗ(x)) a)) = _
    rw [TwoPrimeSet.primaryCongr_apply_mk]
    have hspec :
        specialize (AbelianProPQuotient.mk p (π₁ᵗ(Limits.pullback.snd f η, jη, x)) (e₀ a)) =
          closed (AbelianProPQuotient.mk p (π₁ᵉᵗ(zs)) (new (sp (toProper (e₀.symm (e₀ a)))))) :=
      congrArg closed (AbelianProPQuotient.map_apply_mk p
        (new.comp (sp.comp (toProper.comp (ContinuousMonoidHom.toContinuousMonoidHom e₀.symm))))
        (e₀ a))
    have htarget :
        Q (P (J (AbelianProPQuotient.mk p (π₁ᵉᵗ(x)) a))) =
          AbelianProPQuotient.mk p (π₁ᵉᵗ(zs)) (new (sp (toProper a))) := by
      change AbelianProPQuotient.map p new
        (AbelianProPQuotient.map p (sp.comp back)
          (AbelianProPQuotient.map p op (AbelianProPQuotient.mk p (π₁ᵉᵗ(x)) a))) = _
      rw [AbelianProPQuotient.map_apply_mk, AbelianProPQuotient.map_apply_mk,
        AbelianProPQuotient.map_apply_mk]
      exact congrArg (fun b => AbelianProPQuotient.mk p (π₁ᵉᵗ(zs)) (new (sp b)))
        (DFunLike.congr_fun hcomp a)
    exact hspec.trans ((congrArg (fun a => closed
      (AbelianProPQuotient.mk p (π₁ᵉᵗ(zs)) (new (sp (toProper a)))))
      (e₀.symm_apply_apply a)).trans (congrArg closed htarget.symm))
  let : CompactSpace (Limits.pullback f ηE : Scheme) :=
    QuasiCompact.compactSpace_of_compactSpace baseE
  let : QuasiSeparatedSpace (Limits.pullback f ηE : Scheme) :=
    quasiSeparatedSpace_of_quasiSeparated baseE
  let : ConnectedSpace properK :=
    GeometricallyConnected.connectedSpace_of_subsingleton (Limits.pullback.fst coef baseE)
  have hProper (z : Spec (.of Ω) ⟶ properK) (hz : z ≫ I.inv = yη)
      (w : AbelianProPQuotient p (π₁ᵉᵗ(z))) :
      let backZ := pointedFundamentalGroupHom I.inv z yη hz
      let PZ := AbelianProPQuotient.map p (sp.comp backZ)
      PZ (geometricPrimaryGaloisAut E K baseE z p σ w) = PZ w := by
    have hz' : yη ≫ I.hom = z := by
      rw [← hz, Category.assoc, I.inv_hom_id, Category.comp_id]
    subst z
    exact properCompleteGeometricSpecialization_primary_geometricGaloisAut
      R f s ι hs ηE η hηE yη ys path p σ w
  obtain ⟨w, rfl⟩ := tame.surjective v
  change specialize (tame (geometricPrimaryGaloisAut E K (i ≫ baseE) x p σ (tame.symm (tame w)))) =
    specialize (tame w)
  rw [tame.symm_apply_apply, hfactor, hfactor]
  have hJ :
      J (geometricPrimaryGaloisAut E K (i ≫ baseE) x p σ w) =
        geometricPrimaryGaloisAut E K baseE y p σ (J w) :=
    geometricPrimaryGaloisAut_baseChange E K i baseE x p σ w
  rw [hJ]
  exact congrArg (fun a => closed (Q a)) (hProper y hy (J w))

end DescendedOpen

end AnabelianGeometry.WeightFiltration

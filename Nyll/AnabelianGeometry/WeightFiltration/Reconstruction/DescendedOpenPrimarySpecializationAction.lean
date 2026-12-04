/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.DescendedOpenPrimaryGalois
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.GeometricPrimaryGaloisRepresentation

/-! # The linear specialization of the descended geometric open -/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.FiniteEtale AlgebraicCurve
open CategoryTheory CategoryTheory.Limits EtaleFundamentalGroups EtaleFundamentalGroups.Tame
open ProCGroups.Abelian ProCGroups.Abelian.MixedAbelianProSigma

namespace AnabelianGeometry.WeightFiltration

attribute [local instance] CurveModel.isIntegral CurveModel.isProper CurveModel.smooth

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

/-- The actual p-adic linear specialization is invariant under the original
arithmetic action on the descended geometric open. -/
theorem characteristicPrimarySpecializationLinear_descendedOpen_invariant
    (path : fiber ((x ≫ descendedOpenEtaInclusion f ηE η hηE i) ≫ Limits.pullback.fst f η) ≅
      fiber (ys ≫ Limits.pullback.fst f s)) :
    let jη := descendedOpenEtaInclusion f ηE η hηE i
    let yη := x ≫ jη
    let _ : IsOpenImmersion jη := descendedOpen_isOpenImmersion f ηE η hηE i
    let tame := TwoPrimeSet.primaryCongr p
      (tameProjectionEquivOfCharZero (Limits.pullback.snd f η) jη x)
    let ρ := geometricPrimaryGaloisRepresentation E K (i ≫ Limits.pullback.snd f ηE) x p tame
    let sp := characteristicPrimarySpecialization R f s ι hs η jη x M es js p
      yη ys rfl hys path
    let S := continuousHom_padicLinearMap p
      (AbelianProPQuotient.hasOpenNormalBasisInClass p (π₁ᵗ(pullback.snd f η, jη, x)))
      (AbelianProPQuotient.hasOpenNormalBasisInClass p
        (π₁ᵗ(M.toBase, js, characteristicPrimaryGenericPoint Us))) sp
    ∀ σ : Gal(K/E), S.comp (ρ σ) = S := by
  intro jη yη hj tame ρ sp S σ
  let : IsOpenImmersion jη := hj
  apply LinearMap.ext
  intro v
  apply Additive.toMul.injective
  have hr := geometricPrimaryGaloisRepresentation_toMul E K
    (i ≫ Limits.pullback.snd f ηE) x p tame σ v
  change sp ((ρ σ v).toMul) = sp v.toMul
  change (ρ σ v).toMul = _ at hr
  rw [hr]
  exact characteristicPrimarySpecialization_descendedOpen_geometricGaloisAut
    R f ηE η hηE i x p s ι hs M es js ys hys σ path v.toMul

end DescendedOpen

end AnabelianGeometry.WeightFiltration

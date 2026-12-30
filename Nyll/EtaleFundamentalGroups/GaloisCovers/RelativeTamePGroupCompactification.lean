/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.GaloisCovers.OpenCoverGalois
public import Nyll.EtaleFundamentalGroups.GaloisCovers.TamePGroupCompactificationEtale
public import Nyll.AlgebraicCurves.Places.Ramification.RamificationIndexComp
public import Nyll.AlgebraicCurves.Cohomology.RiemannRoch.Spaces.TwoMulGenusFFSubOneGeSplittingFieldXPowSubC

/-!
# Relative primary covers inside an actual tame tower

The total cover is tame over the original curve. The original ramification
indices multiply in the actual tower. A relative Galois p-group cover thus
has index both prime to p and dividing a p-power, hence index one. This
proves etaleness of its original finite compactification without assuming
relative tameness or any comparison of tame fundamental groups.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicCurve TopologicalSpace
open CategoryTheory.PreGaloisCategory
open AlgebraicCurves.Cohomology.RiemannRoch.Proofs
open TwoMulGenusFFSubOneGeSplittingX.KummerRHPort

namespace EtaleFundamentalGroups

attribute [local instance] CurveModel.isIntegral CurveModel.isProper CurveModel.smooth

local instance relativeCoverFiniteEtale {X : Scheme} (W : FiniteEtale X) :
    IsFiniteEtale W.hom := W.prop

/-- The actual relative p-primary map in a total tame tower has all place
indices one. The relative extension is Galois because its original open
cover is Galois, not because an extra field assumption was imposed. -/
theorem relative_ramificationIndexAlong_eq_one_of_total_isTame
    {K F E L : Type} [Field K] [IsAlgClosed K]
    [Field F] [Field E] [Field L] [Algebra K F] [Algebra K E] [Algebra K L]
    (M : CurveModel K F) (N : CurveModel K E) (P : CurveModel K L)
    {X : Scheme} [IsIntegral X] [IsNormalIntegral X] [IsLocallyNoetherian X]
    (j : X ⟶ M.C) [IsOpenImmersion j]
    (B : FiniteEtale X) [IsConnected B]
    [IsIntegral B.left] [IsNormalIntegral B.left] [IsLocallyNoetherian B.left]
    (R : FiniteEtale B.left) [IsGalois R]
    (htame : Tame.IsTame M.toBase j (FiniteEtale.mk (R.hom ≫ B.hom)))
    (d : N.C ⟶ M.C) (hd : d ≫ M.toBase = N.toBase)
    [IsFinite d] (hdSurj : Function.Surjective d)
    (e : P.C ⟶ N.C) (he : e ≫ N.toBase = P.toBase)
    [IsFinite e] (heSurj : Function.Surjective e)
    (k : B.left ⟶ N.C) [IsOpenImmersion k]
    (hk : k ≫ d = B.hom ≫ j)
    (hkBoundary : ∀ y : N.C, y ∉ Set.range k ↔ d y ∉ Set.range j)
    (l : R.left ⟶ P.C) [IsOpenImmersion l]
    (hl : l ≫ e = R.hom ≫ k)
    (hlBoundary : ∀ y : P.C, y ∉ Set.range l ↔ e y ∉ Set.range k)
    (p : ℕ) [Fact p.Prime] [CharP K p] (hP : IsPGroup p (Aut R))
    (w : Place K L) :
    Place.ramificationIndexAlong (N.finiteCurveFieldMap P e he heSurj) w = 1 := by
  have hR : IsIntegral R.left := isIntegral_left_of_isConnected_finiteEtale R
  let T : FiniteEtale X := FiniteEtale.mk (R.hom ≫ B.hom)
  have : ConnectedSpace T.left := inferInstanceAs (ConnectedSpace R.left)
  have : IsConnected T := FiniteEtale.isConnected_of_connectedSpace_left T
  have hde : (e ≫ d) ≫ M.toBase = P.toBase := by rw [Category.assoc, hd, he]
  have htotalSquare : l ≫ (e ≫ d) = T.hom ≫ j := by
    change l ≫ (e ≫ d) = (R.hom ≫ B.hom) ≫ j
    rw [← Category.assoc, hl, Category.assoc, hk, Category.assoc]
  have htotalBoundary : ∀ y : P.C, y ∉ Set.range l ↔ (e ≫ d) y ∉ Set.range j := by
    intro y
    exact (hlBoundary y).trans (hkBoundary (e y))
  let lT : T.left ⟶ P.C := l
  have : IsOpenImmersion lT := inferInstanceAs (IsOpenImmersion l)
  have hunit := isUnit_ramificationIndexAlong_of_isTame M P j T htame
    (e ≫ d) hde (hdSurj.comp heSurj) lT htotalSquare htotalBoundary w
  let φ := M.finiteCurveFieldMap N d hd hdSurj
  let ψ := N.finiteCurveFieldMap P e he heSurj
  have hφ : φ.toRingHom.IsIntegral := M.finiteCurveFieldMap_integral N d hd hdSurj
  have hψ : ψ.toRingHom.IsIntegral := N.finiteCurveFieldMap_integral P e he heSurj
  have hmaps : M.finiteCurveFieldMap P (e ≫ d) hde (hdSurj.comp heSurj) = ψ.comp φ :=
    finiteCurveFieldMap_comp M N P d hd hdSurj e he heSurj hde
  have hψφ : (ψ.comp φ).toRingHom.IsIntegral := by
    rw [← hmaps]
    exact M.finiteCurveFieldMap_integral P (e ≫ d) hde (hdSurj.comp heSurj)
  rw [hmaps, Place.ramificationIndexAlong_comp φ ψ hφ hψ hψφ, Nat.cast_mul] at hunit
  have hrelUnit : IsUnit ((Place.ramificationIndexAlong ψ w : ℕ) : K) :=
    isUnit_of_mul_isUnit_left hunit
  have hcop : p.Coprime (Place.ramificationIndexAlong ψ w) :=
    (Fact.out : p.Prime).coprime_iff_not_dvd.mpr
      ((CharP.isUnit_natCast_iff (Fact.out : p.Prime)).mp hrelUnit)
  let : Algebra E L := algebraAlong ψ
  have : IsScalarTower K E L := isScalarTower_along ψ
  have : FiniteDimensional E L := N.finiteCurveFieldMap_finite P e he heSurj
  have : _root_.IsGalois E L :=
    isGalois_openCover_of_actual_square N P k R e he heSurj l hl
  have hdiv : Place.ramificationIndexAlong ψ w ∣ Module.finrank E L :=
    ramificationIndex_dvd_finrank_of_isGalois w
  have hdegree : Module.finrank E L = Nat.card (Aut R) := by
    let : Algebra B.left.functionField R.left.functionField := finiteEtaleFunctionFieldAlgebra R
    exact (finrankAlong_openCover_eq_actual N P k R e he heSurj l hl).trans
      (natCard_finiteEtaleAut_eq_finrank_functionField_of_isGalois R inferInstance).symm
  obtain ⟨n, hn⟩ := hP.exists_card_dvd_pow
  exact Nat.eq_one_of_dvd_coprimes (hcop.symm.pow_right n) (dvd_refl _)
    (hdiv.trans (hdegree.symm ▸ hn))

/-- The original finite compactification of a relative p-group cover in a
total tame tower is etale over the compactification of its intermediate cover. -/
theorem relative_compactification_etale_of_total_isTame
    {K F E L : Type} [Field K] [IsAlgClosed K]
    [Field F] [Field E] [Field L] [Algebra K F] [Algebra K E] [Algebra K L]
    (M : CurveModel K F) (N : CurveModel K E) (P : CurveModel K L)
    {X : Scheme} [IsIntegral X] [IsNormalIntegral X] [IsLocallyNoetherian X]
    (j : X ⟶ M.C) [IsOpenImmersion j]
    (B : FiniteEtale X) [IsConnected B]
    [IsIntegral B.left] [IsNormalIntegral B.left] [IsLocallyNoetherian B.left]
    (R : FiniteEtale B.left) [IsGalois R]
    (htame : Tame.IsTame M.toBase j (FiniteEtale.mk (R.hom ≫ B.hom)))
    (d : N.C ⟶ M.C) (hd : d ≫ M.toBase = N.toBase)
    [IsFinite d] (hdSurj : Function.Surjective d)
    (e : P.C ⟶ N.C) (he : e ≫ N.toBase = P.toBase)
    [IsFinite e] (heSurj : Function.Surjective e)
    (k : B.left ⟶ N.C) [IsOpenImmersion k]
    (hk : k ≫ d = B.hom ≫ j)
    (hkBoundary : ∀ y : N.C, y ∉ Set.range k ↔ d y ∉ Set.range j)
    (l : R.left ⟶ P.C) [IsOpenImmersion l]
    (hl : l ≫ e = R.hom ≫ k)
    (hlBoundary : ∀ y : P.C, y ∉ Set.range l ↔ e y ∉ Set.range k)
    (p : ℕ) [Fact p.Prime] [CharP K p] (hP : IsPGroup p (Aut R)) : Etale e := by
  let ψ := N.finiteCurveFieldMap P e he heSurj
  let hψ := N.finiteCurveFieldMap_integral P e he heSurj
  let : Algebra E L := algebraAlong ψ
  have : IsScalarTower K E L := isScalarTower_along ψ
  have : FiniteDimensional E L := N.finiteCurveFieldMap_finite P e he heSurj
  have : Algebra.IsSeparable E L :=
    separableAlong_openCover_of_actual_square N P k R e he heSurj l hl
  obtain ⟨e', _, _, hflat, hlfp, _, hgeneric, _, huniq⟩ :=
    N.exists_finite_flat_hom_of_algHom P ψ hψ (N.finiteCurveFieldMap_finite P e he heSurj)
  have hee' : e = e' := huniq e ((N.finiteCurveFieldMap_generic P e he heSurj).trans
    hgeneric.symm)
  have : Flat e := hee'.symm ▸ hflat
  have : LocallyOfFinitePresentation e := hee'.symm ▸ hlfp
  exact N.finiteFlat_etale_of_ramificationIndex_eq_one_of_perfectField P e
    (N.finiteCurveFieldMap_generic P e he heSurj)
    (relative_ramificationIndexAlong_eq_one_of_total_isTame M N P j B R htame
      d hd hdSurj e he heSurj k hk hkBoundary l hl hlBoundary p hP)

end EtaleFundamentalGroups

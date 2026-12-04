/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.GeometricFiber.FundamentalGroupComposition
public import Nyll.EtaleFundamentalGroups.GeometricFiber.OpenImmersionSurjective
public import Nyll.EtaleFundamentalGroups.GeometricFiber.StrictHenselianProperFiberSurjective
public import Nyll.EtaleFundamentalGroups.FiniteEtale.FiniteField.CoefficientPullback
public import Nyll.EtaleFundamentalGroups.FiniteEtale.FiniteField.ModelOverlap
public import Nyll.SchemeTheory.LocalGeometry.SmoothGenericNormal

/-! # The closed open surjects onto the proper relative fundamental group -/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.PreGaloisCategory
open AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open EtaleFundamentalGroups

namespace AnabelianGeometry.WeightFiltration

private theorem continuousConjAut_eq_transport
    {X : Scheme} {Ω : Type} [Field Ω] {x y : Spec (.of Ω) ⟶ X}
    (h : x = y) (v : π₁ᵉᵗ(x)) :
    continuousConjAut (eqToIso (congrArg fiber h)) v = h ▸ v := by
  subst y
  rfl

private theorem fundamentalGroupHom_comp_surjective_of_common_composite
    {X U V Y : Scheme} (a : X ⟶ U) (b : U ⟶ Y) (c : X ⟶ V) (d : V ⟶ Y)
    (h : a ≫ b = c ≫ d) {Ω : Type} [Field Ω] (y : Spec (.of Ω) ⟶ X)
    (hc : Function.Surjective (fundamentalGroupHom c y))
    (hd : Function.Surjective (fundamentalGroupHom d (y ≫ c))) :
    Function.Surjective ((fundamentalGroupHom b (y ≫ a)).comp (fundamentalGroupHom a y)) := by
  let z := (y ≫ a) ≫ b
  have hz : (y ≫ c) ≫ d = z :=
    (Category.assoc _ _ _).trans ((congrArg (y ≫ ·) h.symm).trans (Category.assoc _ _ _).symm)
  let T := continuousConjAut (eqToIso (congrArg fiber hz))
  let m := fundamentalGroupFactorizationConjugator a b c d (a ≫ b) rfl h y z rfl hz
  have he (v : π₁ᵉᵗ(y)) : fundamentalGroupHom b (y ≫ a) (fundamentalGroupHom a y v) =
      MulAut.conj m (T (fundamentalGroupHom d (y ≫ c) (fundamentalGroupHom c y v))) := by
    rw [show T _ = hz ▸ fundamentalGroupHom d (y ≫ c) (fundamentalGroupHom c y v) from
      continuousConjAut_eq_transport hz _]
    exact fundamentalGroupHom_comp_conj_of_common_composite a b c d (a ≫ b) rfl h y z rfl hz v
  intro w
  obtain ⟨v, hv⟩ := (T.surjective.comp (hd.comp hc)) ((MulAut.conj m).symm w)
  exact ⟨v, (he v).trans
    ((congrArg (MulAut.conj m) hv).trans ((MulAut.conj m).apply_symm_apply w))⟩

/-- At an arbitrary closed geometric point, the actual open fibre map and
the open immersion together surject onto the proper relative group. -/
theorem fundamentalGroupHom_closedOpen_comp_surjective_of_strictHenselian
    {R : Type} [CommRing R] [HenselianLocalRing R]
    [IsSepClosed (IsLocalRing.ResidueField R)] {C U : Scheme}
    (c : C ⟶ Spec (.of R)) [IsProper c] [SmoothOfRelativeDimension 1 c]
    [GeometricallyConnected c] (i : U ⟶ C) [IsOpenImmersion i]
    {Ω : Type} [Field Ω] [IsSepClosed Ω] :
    let s := Spec.map (CommRingCat.ofHom (IsLocalRing.residue R))
    let b := pullback.snd s (i ≫ c)
    ∀ [IsIntegral (pullback c s : Scheme)] (y : Spec (.of Ω) ⟶ pullback s (i ≫ c)),
      Function.Surjective ((fundamentalGroupHom i (y ≫ b)).comp (fundamentalGroupHom b y)) := by
  intro s b hZ y
  let Z := pullback c s
  let d := pullback.snd c s
  let p := pullback.fst c s
  let j := coefficientModelMap s c i ≫ (pullbackSymmetry s c).hom
  let : Smooth c := SmoothOfRelativeDimension.smooth 1 c
  let : Smooth d := inferInstanceAs (Smooth (pullback.snd c s))
  let : IsLocallyNoetherian Z := LocallyOfFiniteType.isLocallyNoetherian d
  let : IsNormalIntegral Z := Smooth.isNormalIntegral_of_isIntegral d
  let : IsOpenImmersion (coefficientModelMap s c i) :=
    MorphismProperty.of_isPullback (P := @IsOpenImmersion)
      (coefficientBaseChange_isPullback s c i).flip inferInstance
  let : IsOpenImmersion j := inferInstanceAs
    (IsOpenImmersion (coefficientModelMap s c i ≫ (pullbackSymmetry s c).hom))
  have hm : j ≫ p = b ≫ i := by
    change (coefficientModelMap s c i ≫ (pullbackSymmetry s c).hom) ≫ pullback.fst c s = _
    rw [Category.assoc, pullbackSymmetry_hom_comp_fst]
    exact pullback.lift_snd _ _ _
  let : Nonempty (pullback s (i ≫ c) : Scheme) := ⟨y (IsLocalRing.closedPoint Ω)⟩
  have hj := fundamentalGroupHom_surjective_of_isOpenImmersion j y
  have hp := fundamentalGroupHom_smoothProper_fiberFst_surjective_of_strictHenselian R c s (y ≫ j)
  exact fundamentalGroupHom_comp_surjective_of_common_composite b i j p hm.symm y hj hp

end AnabelianGeometry.WeightFiltration

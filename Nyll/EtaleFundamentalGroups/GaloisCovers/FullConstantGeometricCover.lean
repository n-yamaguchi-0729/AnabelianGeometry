/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Models.Rational.RationalConfigurationIteratedBaseChange
public import Nyll.SchemeTheory.Pi1.FiniteEtale.Basic

/-! # The geometric component of a cover over its full constants -/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace AlgebraicGeometry.FiniteEtale

/-- The chosen geometric curve over the cover's own constants is again a
finite étale cover of the actual geometrically connected base curve. -/
theorem exists_geometric_finiteEtale_over_fullConstants
    (k E K : Type) [Field k] [Field E] [Field K]
    [Algebra k E] [Algebra k K] [Algebra E K] [IsScalarTower k E K]
    [IsFiniteEtale (Spec.algebraMap k E)]
    {X Y : Scheme} (f : X ⟶ Spec (.of k)) (g : Y ⟶ Spec (.of E))
    (v : Y ⟶ X) [IsFiniteEtale v]
    (h : v ≫ f = g ≫ Spec.algebraMap k E) :
    let c := Spec.algebraMap E K
    let d := Spec.algebraMap k K
    ∃ a : (Limits.pullback c g : Scheme) ⟶ (Limits.pullback d f : Scheme),
      IsFiniteEtale a ∧
      a ≫ Limits.pullback.fst d f = Limits.pullback.fst c g ∧
      a ≫ Limits.pullback.snd d f = Limits.pullback.snd c g ≫ v := by
  intro c d
  let b := Spec.algebraMap k E
  let f₀ := Limits.pullback.fst b f
  let p₀ := Limits.pullback.snd b f
  let v₀ : Y ⟶ Limits.pullback b f := Limits.pullback.lift g v h.symm
  have hv₀ : v₀ ≫ p₀ = v :=
    Limits.pullback.lift_snd _ _ _
  have he₀ : v₀ ≫ f₀ = g :=
    Limits.pullback.lift_fst _ _ _
  have hComp : IsFiniteEtale (v₀ ≫ p₀) := by
    rw [hv₀]
    infer_instance
  have hpEtale : IsFiniteEtale p₀ :=
    MorphismProperty.of_isPullback (P := @IsFiniteEtale)
      (IsPullback.of_hasPullback b f) (inferInstance : IsFiniteEtale (Spec.algebraMap k E))
  have hvEtale : IsFiniteEtale v₀ :=
    MorphismProperty.of_postcomp (@IsFiniteEtale : MorphismProperty Scheme)
      (W' := (@IsFiniteEtale : MorphismProperty Scheme)) v₀ p₀
      hpEtale hComp
  let vK : (Limits.pullback c g : Scheme) ⟶ (Limits.pullback c f₀ : Scheme) :=
    Limits.pullback.lift (Limits.pullback.fst c g) (Limits.pullback.snd c g ≫ v₀) (by
      rw [Category.assoc, he₀, Limits.pullback.condition])
  have vKfst : vK ≫ Limits.pullback.fst c f₀ = Limits.pullback.fst c g :=
    Limits.pullback.lift_fst _ _ _
  have vKsnd : vK ≫ Limits.pullback.snd c f₀ = Limits.pullback.snd c g ≫ v₀ :=
    Limits.pullback.lift_snd _ _ _
  have hSquare : IsPullback vK (Limits.pullback.snd c g) (Limits.pullback.snd c f₀) v₀ := by
    refine IsPullback.of_right ?_ vKsnd (IsPullback.of_hasPullback c f₀)
    rw [vKfst, he₀]
    exact IsPullback.of_hasPullback c g
  let : IsFiniteEtale vK :=
    MorphismProperty.of_isPullback (P := @IsFiniteEtale) hSquare.flip hvEtale
  have hTower : c ≫ b = d := by
    change Spec.map _ ≫ Spec.map _ = Spec.map _
    rw [← Spec.map_comp]
    apply congrArg Spec.map
    apply CommRingCat.hom_ext
    exact IsScalarTower.algebraMap_eq k E K |>.symm
  let I := coefficientTowerPullbackIso b c d hTower f f₀ rfl
  refine ⟨vK ≫ I.hom, ?_, ?_, ?_⟩
  · exact @IsFiniteEtale.mk _ _ _ inferInstance inferInstance
  · rw [Category.assoc, coefficientTowerPullbackIso_hom_fst, vKfst]
  · rw [Category.assoc, coefficientTowerPullbackIso_hom_snd b c d hTower f f₀ rfl,
      ← Category.assoc, vKsnd, Category.assoc, hv₀]

end AlgebraicGeometry.FiniteEtale

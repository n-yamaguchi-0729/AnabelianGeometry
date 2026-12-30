/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.ConstantCovers.ConstantCoverHyperbolicity
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.PicardFrobeniusDivisibility

/-!
# Coefficient Frobenius through a finite intermediate field

The point comparison is expressed on the original compact curve. A
rational point on a finite constant extension is sufficient for using
the Picard representation and the weight separation.
-/

public section

open AlgebraicGeometry AlgebraicGeometry.SmoothProperCurve
open CategoryTheory CategoryTheory.Limits AlgebraicCurve
open NeronModelInfra

namespace AnabelianGeometry.FiniteField

variable {k : Type} [Field k] (E : Type) [Field E] [Fintype E] [Algebra k E]
  {K F : Type} [Field K] [IsAlgClosed K] [Algebra k K] [Algebra E K]
  [IsScalarTower k E K] [Algebra.IsAlgebraic E K]
  [Field F] [Algebra K F] [IsCurveOver K F]
  {C : Scheme} (c : C ⟶ Spec (.of k)) [IsProper c]
  [SmoothOfRelativeDimension 1 c] [GeometricallyIntegral c]

/-- For coefficient Frobenius over a field of definition of a base point,
one can test its action on places after projecting to the original curve. -/
theorem exists_constantModelFrobenius_with_divisible_vanishing
    (ε : SchemeHomOver (specMap k E) c)
    (M : CurveModel K F) (eC : M.C ≅ pullback c (specMap k K))
    (heC : eC.hom ≫ pullback.snd c (specMap k K) = M.toBase) :
    let σ := FiniteField.frobeniusAlgEquivOfAlgebraic E K
    ∃ g : SemilinearAut K F,
      (∀ a, SemilinearAut.baseAut g a = a ^ Fintype.card E) ∧
      (∀ x y : SchemeHomOver (𝟙 (Spec (.of K))) M.toBase,
        y.val ≫ eC.hom ≫ pullback.fst c (specMap k K) =
          Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ x.val ≫
            eC.hom ≫ pullback.fst c (specMap k K) →
        M.pointEquivPlace y = g • M.pointEquivPlace x) ∧
      ∀ {A : Type} [AddCommGroup A] (f : A →+ Pic0 K F),
        (∀ a : A, ∃ n : ℕ+, IsUnit ((n : ℕ) : E) ∧ (n : ℕ) • a = 0) →
        (∀ n : ℕ+, Function.Surjective fun a : A => (n : ℕ) • a) →
        (∀ a, g • f a = Fintype.card E • f a) → f = 0 := by
  intro σ
  let cE := baseChange k c E
  let s := specMap E K
  let ε' : SchemeHomOver (𝟙 (Spec (.of E))) cE :=
    ⟨pullback.lift ε.val (𝟙 _) (ε.property.trans (Category.id_comp _).symm),
      pullback.lift_snd _ _ _⟩
  let i : pullback cE s ≅ pullback c (specMap k K) :=
    pullbackLeftPullbackSndIso c (specMap k E) s ≪≫
      pullback.congrHom rfl (constantCoverSpectrum_tower k E K)
  have hi : i.hom ≫ pullback.snd c (specMap k K) = pullback.snd cE s := by
    simp only [i, cE, Iso.trans_hom, Category.assoc, SmoothProperCurve.baseChange,
      pullback.congrHom_hom, pullback.map, pullback.lift_snd,
      Category.comp_id]
    exact pullbackLeftPullbackSndIso_hom_snd c (specMap k E) s
  have hi' : i.hom ≫ pullback.fst c (specMap k K) =
      pullback.fst cE s ≫ pullback.fst c (specMap k E) := by
    simp only [i, cE, Iso.trans_hom, Category.assoc, SmoothProperCurve.baseChange,
      pullback.congrHom_hom, pullback.map, pullback.lift_fst,
      Category.comp_id]
    exact pullbackLeftPullbackSndIso_hom_fst c (specMap k E) s
  let e := eC ≪≫ i.symm
  have he : e.hom ≫ pullback.snd cE s = M.toBase := by
    rw [← hi, ← Category.assoc, show e.hom ≫ i.hom = eC.hom from
      (Category.assoc _ _ _).trans ((congrArg (eC.hom ≫ ·) i.inv_hom_id).trans
        (Category.comp_id _)), heC]
  have he' : e.hom ≫ pullback.fst cE s ≫ pullback.fst c (specMap k E) =
      eC.hom ≫ pullback.fst c (specMap k K) := by
    rw [← hi']
    exact (Category.assoc _ _ _).trans
      (congrArg (eC.hom ≫ ·) (i.inv_hom_id_assoc _))
  obtain ⟨g, hg, hpt, hv⟩ :=
    exists_pic0Frobenius_with_divisible_vanishing E cE ε' M e he
  refine ⟨g, hg, ?_, hv⟩
  intro x y hxy
  apply hpt
  apply pullback.hom_ext
  · simp only [Category.assoc]
    erw [he']
    exact hxy
  · have hs : Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ s = s := by
      change Spec.map (CommRingCat.ofHom σ.toRingHom) ≫
        Spec.map (CommRingCat.ofHom (algebraMap E K)) = _
      rw [← Spec.map_comp]
      exact congrArg (fun f => Spec.map (CommRingCat.ofHom f))
        (show σ.toRingHom.comp (algebraMap E K) = algebraMap E K from
          RingHom.ext (fun a => σ.commutes a))
    have hq : pullback.fst cE s ≫ pullback.snd c (specMap k E) =
        pullback.snd cE s ≫ s := pullback.condition
    have hh (z : SchemeHomOver (𝟙 (Spec (.of K))) M.toBase) :
        z.val ≫ e.hom ≫ pullback.fst cE s ≫ pullback.snd c (specMap k E) = s := by
      rw [hq, ← Category.assoc e.hom, he, ← Category.assoc, z.property, Category.id_comp]
    simp only [Category.assoc]
    erw [hh y, hh x]
    exact hs.symm

end AnabelianGeometry.FiniteField

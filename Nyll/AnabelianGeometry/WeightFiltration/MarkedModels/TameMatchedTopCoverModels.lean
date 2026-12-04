module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.EtaleFundamentalGroups.GeometricFiber.PointedFiniteStageCover
public import Nyll.AnabelianGeometry.WeightFiltration.MarkedModels.TwoPrimeSetTopCover

/-! # Matched top cover models over the same finite constant field -/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open ProCGroups ProCGroups.ProC ProCGroups.Abelian.MixedAbelianProSigma

namespace EtaleFundamentalGroups.Tame

universe u

variable (k κ : Type u) [Field k] [Field κ] [Algebra k κ]
  [IsAlgClosure k κ] [IsSepClosure k κ] [IsSepClosed κ]
  {C₁ C₂ X₁ X₂ : Scheme.{u}} [IsIntegral C₁] [IsIntegral C₂] [IsIntegral X₁] [IsIntegral X₂]
  (c₁ : C₁ ⟶ Spec (.of k)) (c₂ : C₂ ⟶ Spec (.of k))
  [SmoothOfRelativeDimension 1 c₁] [SmoothOfRelativeDimension 1 c₂]
  (j₁ : X₁ ⟶ C₁) (j₂ : X₂ ⟶ C₂) [IsOpenImmersion j₁] [IsOpenImmersion j₂]
  [GeometricallyConnected (j₁ ≫ c₁)] [GeometricallyConnected (j₂ ≫ c₂)]
  [QuasiCompact (j₁ ≫ c₁)] [QuasiCompact (j₂ ≫ c₂)]
  [QuasiSeparated (j₁ ≫ c₁)] [QuasiSeparated (j₂ ≫ c₂)]
  {Ω₁ Ω₂ : Type u} [Field Ω₁] [Field Ω₂] [IsSepClosed Ω₁] [IsSepClosed Ω₂]
  (x₁ : Spec (.of Ω₁) ⟶ X₁) (x₂ : Spec (.of Ω₂) ⟶ X₂)
  (sigma sigma' : Set ℕ)

local notation "π₁" => tameArithmeticProjection k κ c₁ j₁ x₁
local notation "π₂" => tameArithmeticProjection k κ c₂ j₂ x₂
local notation "p₁" => TwoPrimeSet.arithmeticAbelianProjection sigma sigma' π₁
local notation "p₂" => TwoPrimeSet.arithmeticAbelianProjection sigma sigma' π₂

/-- Matched arithmetic open sections of the intrinsic abelian layer give
pointed, geometrically connected models over the same finite constant field. -/
theorem exists_tameMarked_topCoverModels :
    let P₁ := TwoPrimeSet.ArithmeticQuotient sigma sigma' (π₁).toMonoidHom.ker
    let P₂ := TwoPrimeSet.ArithmeticQuotient sigma sigma' (π₂).toMonoidHom.ker
    ∀ (Φ : P₁ ≃ₜ* P₂) (hΦ : ∀ g, TwoPrimeSet.arithmeticProjection sigma sigma' π₂ (Φ g) =
        TwoPrimeSet.arithmeticProjection sigma sigma' π₁ g)
      (U : OpenNormalSubgroup (TwoPrimeSet.ArithmeticAbelianQuotient sigma sigma' π₁)),
      let V := TwoPrimeSet.abelianFirstCoverSectionOfMarked sigma sigma' π₁ π₂ Φ hΦ U
      let N₁ := TwoPrimeSet.abelianFirstTopEtaleArithmetic sigma sigma' π₁ U
        (tameProjection c₁ j₁ x₁)
      let N₂ := TwoPrimeSet.abelianFirstTopEtaleArithmetic sigma sigma' π₂ V
        (tameProjection c₂ j₂ x₂)
      ∃ G : OpenSubgroup Gal(κ/k),
        (G : Subgroup Gal(κ/k)) = (U : Subgroup _).map (p₁).toMonoidHom ∧
        let E := arithmeticCoverFixedField G
        let : IsFiniteEtale (Spec.map (CommRingCat.ofHom (algebraMap k E))) :=
          constantField_specMap_isFiniteEtale k E
        Nonempty (PointedFiniteStageCover k κ E (j₁ ≫ c₁) x₁ N₁.toOpenSubgroup) ∧
          Nonempty (PointedFiniteStageCover k κ E (j₂ ≫ c₂) x₂ N₂.toOpenSubgroup) := by
  intro P₁ P₂ Φ hΦ U V N₁ N₂
  have hsurj : Function.Surjective p₁ := by
    intro σ
    obtain ⟨g, hg⟩ := arithmeticFundamentalGroupHom_surjective k κ (j₁ ≫ c₁) x₁ σ
    refine ⟨TwoPrimeSet.arithmeticAbelianMk sigma sigma' π₁ (tameProjection c₁ j₁ x₁ g), ?_⟩
    exact (TwoPrimeSet.arithmeticAbelianProjection_apply_mk sigma sigma' π₁ _).trans
      ((tameArithmeticProjection_apply_projection k κ c₁ j₁ x₁ g).trans hg)
  let G := (OpenNormalSubgroup.map p₁
    (ProCGroups.ContinuousMonoidHom.isOpenMap_of_surjective_compact_t2 p₁ hsurj) hsurj
    U).toOpenSubgroup
  refine ⟨G, rfl, ?_⟩
  let E := arithmeticCoverFixedField G
  let : IsFiniteEtale (Spec.map (CommRingCat.ofHom (algebraMap k E))) :=
    constantField_specMap_isFiniteEtale k E
  let : IsSepClosure E κ :=
    ⟨IsSepClosure.sep_closed k, Algebra.isSeparable_tower_top_of_isSeparable k E κ⟩
  have hG : E.fixingSubgroup = (U : Subgroup _).map (p₁).toMonoidHom :=
    arithmeticCoverFixedField_fixingSubgroup G
  have ht₁ : (π₁).comp (tameProjection c₁ j₁ x₁) =
      arithmeticFundamentalGroupHom k κ (j₁ ≫ c₁) x₁ :=
    ContinuousMonoidHom.ext (tameArithmeticProjection_apply_projection k κ c₁ j₁ x₁)
  have ht₂ : (π₂).comp (tameProjection c₂ j₂ x₂) =
      arithmeticFundamentalGroupHom k κ (j₂ ≫ c₂) x₂ :=
    ContinuousMonoidHom.ext (tameArithmeticProjection_apply_projection k κ c₂ j₂ x₂)
  have h₁ := TwoPrimeSet.abelianFirstTopEtaleArithmetic_over_base sigma sigma' π₁ U
    (tameProjection c₁ j₁ x₁) (tameProjection_surjective c₁ j₁ x₁)
  have h₂ := TwoPrimeSet.abelianFirstTopEtaleArithmetic_over_base sigma sigma' π₂ V
    (tameProjection c₂ j₂ x₂) (tameProjection_surjective c₂ j₂ x₂)
  rw [ht₁] at h₁
  rw [ht₂] at h₂
  have hV : (V : Subgroup _).map (p₂).toMonoidHom = (U : Subgroup _).map (p₁).toMonoidHom :=
    TwoPrimeSet.abelianFirstCoverSectionOfMarked_over_base sigma sigma' π₁ π₂ Φ hΦ U
  exact ⟨⟨pointedFiniteStageCoverOfOpenSubgroup k κ E (j₁ ≫ c₁) x₁ N₁.toOpenSubgroup
    (h₁.trans hG.symm)⟩, ⟨pointedFiniteStageCoverOfOpenSubgroup k κ E (j₂ ≫ c₂) x₂ N₂.toOpenSubgroup
    (h₂.trans (hV.trans hG.symm))⟩⟩

end EtaleFundamentalGroups.Tame

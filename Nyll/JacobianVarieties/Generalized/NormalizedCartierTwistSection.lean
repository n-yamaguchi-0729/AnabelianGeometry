/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JacobianVarieties.Generalized.NormalizedSectionNonzero
public import Nyll.JacobianVarieties.Generalized.NormalizedSectionLift
public import Nyll.JacobianVarieties.Generalized.NonzeroPointTwistSection
public import Nyll.AlgebraicCurves.Cohomology.Sheaves.Vanishing.InvertibleEulerCharBaseChange
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Sections.SectionVanishingClosedSubscheme
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.InvertibleIdealFiniteFinrankMulSubschemeCompEqAdd
public import Nyll.SchemeTheory.Divisors.StalkIdealExt

/-! # Normalized sections from a finite Cartier twist over the ground field -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry.Scheme.Modules

namespace AlgebraicGeometry.GeneralizedJacobian.RigidifiedLineBundle

variable {K : Type u} [Field K] {X : Scheme.{u}}
  (c : X ⟶ Spec (.of K)) [IsProper c] (𝒱 : X.TwoAffineOpenCover)

include 𝒱 in
private theorem finite_and_rank_pow_succ
    (Q : X.IdealSheafData) (hQ : Q.IsInvertible) [IsFinite (Q.subschemeι ≫ c)]
    (t : Spec (.of K)) (n : ℕ) :
    IsFinite ((Q ^ (n + 1)).subschemeι ≫ c) ∧
      ((Q ^ (n + 1)).subschemeι ≫ c).finrank t = (n + 1) * (Q.subschemeι ≫ c).finrank t := by
  induction n with
  | zero => rw [zero_add, pow_one, one_mul]; exact ⟨inferInstance, rfl⟩
  | succ n ih =>
    obtain ⟨hfinite, hrank⟩ := ih
    have : IsFinite ((Q ^ (n + 1)).subschemeι ≫ c) := hfinite
    rw [pow_succ]
    obtain ⟨hf, hr⟩ :=
      (hQ.pow (n + 1)).isFinite_and_finrank_mul_subscheme_comp_eq_add c 𝒱 hQ t
    exact ⟨hf, hr.trans (by rw [hrank, Nat.add_mul (n + 1) 1, Nat.one_mul])⟩

variable [IsIntegral X] [SmoothOfRelativeDimension 1 c] [GeometricallyIntegral c]

include 𝒱 in
/-- A nonempty finite Cartier divisor disjoint from the modulus supplies a
twist with a nonzero global section inducing the specified frame. The
divisor used for the twist may be a closed point of any residue degree. -/
theorem exists_nonzero_normalized_cartierTwistSection
    (I Q : X.IdealSheafData) (hI : I.IsInvertible) (hQ : Q.IsInvertible)
    [IsFinite (Q.subschemeι ≫ c)] [Nonempty Q.subscheme]
    (havoid : ∀ z : I.subscheme, I.subschemeι z ∉ Q.support)
    (M : RigidifiedLineBundle I.subschemeι) :
    ∃ n : ℕ, ∃ ha : ∀ z : I.subscheme, I.subschemeι z ∉ (Q ^ (n + 1)).support,
      ∃ s : 𝟙_ X.Modules ⟶ M.L ⊗ (Q ^ (n + 1)).invModule,
        s ≠ 0 ∧ pullbackSection I.subschemeι s ≫
          (M.tensor (ofInvertibleIdeal I.subschemeι (Q ^ (n + 1))
            (hQ.pow (n + 1)) ha)).trivialization.hom = 𝟙 (𝟙_ I.subscheme.Modules) := by
  let t := IsLocalRing.closedPoint K
  let d := (Q.subschemeι ≫ c).finrank t
  have hd : 0 < d := by
    obtain ⟨z⟩ := ‹Nonempty Q.subscheme›
    have hr := (Q.subschemeι ≫ c).one_le_finrank_map z
    rw [Subsingleton.elim ((Q.subschemeι ≫ c) z) t] at hr
    exact hr
  let χ (L : X.Modules) : ℤ :=
    (Module.finrank K (𝒱.sectionsOf c L).H0 : ℤ) - Module.finrank K (𝒱.sectionsOf c L).H1
  let g := Module.finrank K (𝒱.sectionsOf c (𝟙_ X.Modules)).H1
  let L := M.L ⊗ I.module
  let n := ((2 * (g : ℤ) - 1 + χ (𝟙_ X.Modules) - χ L).toNat + (-χ M.L).toNat)
  let P := Q ^ (n + 1)
  have hP : P.IsInvertible := hQ.pow (n + 1)
  have ha : ∀ z : I.subscheme, I.subschemeι z ∉ P.support := by
    change ∀ z : I.subscheme, I.subschemeι z ∉ (Q ^ (n + 1)).support
    rwa [Scheme.IdealSheafData.support_pow_succ]
  have ⟨hfin, hdeg⟩ := finite_and_rank_pow_succ c 𝒱 Q hQ t n
  have hdeg' (x : Spec (.of K)) : (P.subschemeι ≫ c).finrank x = (n + 1) * d := by
    rw [Subsingleton.elim x t]
    exact hdeg
  have hsize : (n : ℤ) + 1 ≤ (((n + 1) * d : ℕ) : ℤ) := by
    exact_mod_cast Nat.le_mul_of_pos_right (n + 1) hd
  let T := M.tensor (ofInvertibleIdeal I.subschemeι P hP ha)
  refine ⟨n, ha, ?_⟩
  rcases isEmpty_or_nonempty I.subscheme with hIempty | hInonempty
  · have : IsEmpty I.subscheme := hIempty
    have hχ := hP.eulerChar_sectionsOf_tensor_invModule_eq c hfin hdeg' M.L
      M.isInvertible 𝒱
    have hpos : 0 < Module.finrank K (𝒱.sectionsOf c (M.L ⊗ P.invModule)).H0 := by
      change χ (M.L ⊗ P.invModule) = χ M.L + (((n + 1) * d : ℕ) : ℤ) at hχ
      have hn : (-χ M.L).toNat ≤ n := Nat.le_add_left _ _
      have hχpos : 0 < χ (M.L ⊗ P.invModule) := by omega
      dsimp only [χ] at hχpos
      omega
    obtain ⟨s, hs⟩ :=
      Scheme.Modules.IsInvertible.exists_nonzero_section_of_finrank_H0_pos c 𝒱 _ hpos
    refine ⟨s, hs, ?_⟩
    apply sub_eq_zero.mp
    apply ((Scheme.Modules.isInvertible_unit I.subscheme).zeroSchemeIdeal_eq_bot_iff _).mp
    exact Scheme.IdealSheafData.ext_of_stalkIdeal_eq (fun y => isEmptyElim y)
  · have : Nonempty I.subscheme := hInonempty
    let e : (T.L ⊗ I.module) ≅ (L ⊗ P.invModule) :=
      α_ M.L P.invModule I.module ≪≫
        whiskerLeftIso M.L (β_ P.invModule I.module) ≪≫
          (α_ M.L I.module P.invModule).symm
    obtain ⟨⟨e0⟩, ⟨e1⟩⟩ := 𝒱.sectionsOf_linearEquiv_of_moduleIso c e
    have hχ := hP.eulerChar_sectionsOf_tensor_invModule_eq c hfin hdeg' L
      (M.isInvertible.tensor hI.isInvertible_module) 𝒱
    have hb : 2 * (g : ℤ) - 1 ≤ χ (T.L ⊗ I.module) - χ (𝟙_ X.Modules) := by
      change χ (L ⊗ P.invModule) = χ L + (((n + 1) * d : ℕ) : ℤ) at hχ
      have hn : (2 * (g : ℤ) - 1 + χ (𝟙_ X.Modules) - χ L).toNat ≤ n :=
        Nat.le_add_right _ _
      dsimp only [χ]
      rw [e0.finrank_eq, e1.finrank_eq]
      change 2 * (g : ℤ) - 1 ≤ χ (L ⊗ P.invModule) - χ (𝟙_ X.Modules)
      omega
    have : Subsingleton (𝒱.sectionsOf c (T.L ⊗ I.module)).H1 := by
      open Scheme.Modules.IsInvertible in
      exact subsingleton_H1_sectionsOf_of_le_eulerChar_sub_of_geometricallyIntegral
        c (T.L ⊗ I.module) (T.isInvertible.tensor hI.isInvertible_module) 𝒱 hb
    obtain ⟨s, hs⟩ := exists_normalizedSection_of_H1 c 𝒱 I hI T
    exact ⟨s, normalizedSection_ne_zero T s hs, hs⟩

end AlgebraicGeometry.GeneralizedJacobian.RigidifiedLineBundle

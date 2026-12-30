/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.Cohomology.ProperOpenWittRelationLift
public import Nyll.EtaleFundamentalGroups.Cohomology.AffineWittCohomologyKernel

/-!
# Lifting actual compatible affine Witt classes on a proper cover

Equality in the original derived H¹ on the overlap supplies an actual
Witt primitive by the existing normal-affine exact kernel. Properness
corrects that relation one Witt length higher, retaining both prescribed
local coefficients. The resulting overlap equality is again in actual H¹.

This is the local compatibility step; global cohomology gluing remains
separate and is not an additional hypothesis here.
-/

@[expose] public section

noncomputable section

namespace AlgebraicGeometry.Scheme.TwoAffineOpenCover

open CategoryTheory EtaleFundamentalGroups.Cohomology

variable {K : Type} [Field K] [IsAlgClosed K] (p : ℕ) [Fact p.Prime] [CharP K p]
  {X : Scheme} (𝒱 : X.TwoAffineOpenCover) (c : X ⟶ Spec (CommRingCat.of K))
  [IsProper c]
  [IsIntegral (𝒱.U0 ⊓ 𝒱.U1).toScheme] [IsNormalIntegral (𝒱.U0 ⊓ 𝒱.U1).toScheme]
  [Nontrivial Γ((𝒱.U0 ⊓ 𝒱.U1).toScheme, ⊤)]
  [CharP Γ((𝒱.U0 ⊓ 𝒱.U1).toScheme, ⊤) p]
  (Ω : Type) [Field Ω] [Algebra (𝒱.U0 ⊓ 𝒱.U1).toScheme.functionField Ω]
  [IsSepClosed Ω] [IsSepClosure (𝒱.U0 ⊓ 𝒱.U1).toScheme.functionField Ω]
  [CharP Ω p]

local instance : IsAffine (𝒱.U0 ⊓ 𝒱.U1).toScheme := 𝒱.isAffineOpen_inf

local instance (n : ℕ) : NeZero (p ^ n) :=
  ⟨pow_ne_zero n (Fact.out : p.Prime).ne_zero⟩

include c in
/-- Compatible original affine coefficients admit compatible lifts of the
same coefficients; both compatibility equalities are actual derived H¹ equalities. -/
theorem exists_compatible_affineWitt_lifts (n : ℕ)
    (a₀ : TruncatedWittVector p n Γ(𝒱.U0.toScheme, ⊤))
    (a₁ : TruncatedWittVector p n Γ(𝒱.U1.toScheme, ⊤))
    (hcompat :
      affineWittCohomologyClass (𝒱.U0 ⊓ 𝒱.U1).toScheme Ω p n
          (TruncatedWittVector.map
            (X.homOfLE (inf_le_left : 𝒱.U0 ⊓ 𝒱.U1 ≤ 𝒱.U0)).appTop.hom a₀) =
        affineWittCohomologyClass (𝒱.U0 ⊓ 𝒱.U1).toScheme Ω p n
          (TruncatedWittVector.map
            (X.homOfLE (inf_le_right : 𝒱.U0 ⊓ 𝒱.U1 ≤ 𝒱.U1)).appTop.hom a₁)) :
    ∃ (A₀ : TruncatedWittVector p (n + 1) Γ(𝒱.U0.toScheme, ⊤))
      (A₁ : TruncatedWittVector p (n + 1) Γ(𝒱.U1.toScheme, ⊤)),
      TruncatedWittVector.truncate (Nat.le_succ n) A₀ = a₀ ∧
        TruncatedWittVector.truncate (Nat.le_succ n) A₁ = a₁ ∧
        affineWittCohomologyClass (𝒱.U0 ⊓ 𝒱.U1).toScheme Ω p (n + 1)
          (TruncatedWittVector.map
            (X.homOfLE (inf_le_left : 𝒱.U0 ⊓ 𝒱.U1 ≤ 𝒱.U0)).appTop.hom A₀) =
        affineWittCohomologyClass (𝒱.U0 ⊓ 𝒱.U1).toScheme Ω p (n + 1)
          (TruncatedWittVector.map
            (X.homOfLE (inf_le_right : 𝒱.U0 ⊓ 𝒱.U1 ≤ 𝒱.U1)).appTop.hom A₁) := by
  let W := (𝒱.U0 ⊓ 𝒱.U1).toScheme
  have : IsAffine W := 𝒱.isAffineOpen_inf
  let j₀ := X.homOfLE (inf_le_left : 𝒱.U0 ⊓ 𝒱.U1 ≤ 𝒱.U0)
  let j₁ := X.homOfLE (inf_le_right : 𝒱.U0 ⊓ 𝒱.U1 ≤ 𝒱.U1)
  obtain ⟨b, hb⟩ := (affineWittCohomologyClass_eq_iff W Ω p n
    (TruncatedWittVector.map j₀.appTop.hom a₀)
    (TruncatedWittVector.map j₁.appTop.hom a₁)).mp hcompat
  have hrel : TruncatedWittVector.map (frobenius Γ(W, ⊤) p) b - b +
      TruncatedWittVector.map j₁.appTop.hom a₁ -
        TruncatedWittVector.map j₀.appTop.hom a₀ = 0 := by
    rw [hb]
    abel
  obtain ⟨B, A₀, A₁, hB, hA₀, hA₁, hrel'⟩ :=
    exists_witt_open_relation_lift p 𝒱 c n b a₀ a₁ hrel
  refine ⟨WittVector.truncate (n + 1) A₀, WittVector.truncate (n + 1) A₁, ?_, ?_, ?_⟩
  · exact (TruncatedWittVector.truncate_wittVector_truncate (Nat.le_succ n) A₀).trans hA₀
  · exact (TruncatedWittVector.truncate_wittVector_truncate (Nat.le_succ n) A₁).trans hA₁
  · apply (affineWittCohomologyClass_eq_iff W Ω p (n + 1) _ _).mpr
    refine ⟨WittVector.truncate (n + 1) B, ?_⟩
    rw [TruncatedWittVector.map_wittVector_truncate,
      TruncatedWittVector.map_wittVector_truncate, TruncatedWittVector.map_wittVector_truncate]
    simp only [map_sub, map_add] at hrel'
    linear_combination hrel'

end AlgebraicGeometry.Scheme.TwoAffineOpenCover

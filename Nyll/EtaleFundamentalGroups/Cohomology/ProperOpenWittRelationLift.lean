/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.Cohomology.WittCechRelationLift
public import Nyll.SchemeTheory.Affine.SeparatedIntersections

/-!
# Witt relation lifting on the original affine open schemes

The two-chart coherent complex uses Γ(X,U), while native affine Witt characters use Γ(U,⊤).
The actual opens `topIso` and the existing restriction square transport the proper
correction to precisely these original affine scheme rings. No section-ring identification
is silently assumed.
-/

@[expose] public section

noncomputable section

namespace AlgebraicGeometry.Scheme.TwoAffineOpenCover

open CategoryTheory Opposite
open AlgebraicCurves.Geometry.Schemes.Proofs
  IsSeparated_isAffineOpen_inf_and_exists_eq_sum_mul_of_isAffineOpen.IntSurj28

universe u

variable {K : Type u} [Field K] [IsAlgClosed K] (p : ℕ) [Fact p.Prime] [CharP K p]
  {X : Scheme.{u}} (𝒱 : X.TwoAffineOpenCover) (c : X ⟶ Spec (CommRingCat.of K))
  [IsProper c]

include c in
/-- Properness supplies the correction in the actual three affine scheme
rings, using their actual open-immersion section pullbacks. -/
theorem exists_artinSchreier_open_decomposition
    (a : Γ((𝒱.U0 ⊓ 𝒱.U1).toScheme, ⊤)) :
    ∃ (b : Γ((𝒱.U0 ⊓ 𝒱.U1).toScheme, ⊤))
      (a₀ : Γ(𝒱.U0.toScheme, ⊤)) (a₁ : Γ(𝒱.U1.toScheme, ⊤)),
      a = b ^ p - b +
        (X.homOfLE (inf_le_right : 𝒱.U0 ⊓ 𝒱.U1 ≤ 𝒱.U1)).appTop a₁ -
        (X.homOfLE (inf_le_left : 𝒱.U0 ⊓ 𝒱.U1 ≤ 𝒱.U0)).appTop a₀ := by
  let W := 𝒱.U0 ⊓ 𝒱.U1
  obtain ⟨b, a₀, a₁, ha⟩ := exists_artinSchreier_cech_decomposition p 𝒱 c
    (W.topIso.hom a)
  change Γ(X, W) at b
  change Γ(X, 𝒱.U0) at a₀
  change Γ(X, 𝒱.U1) at a₁
  change W.topIso.hom a = b ^ p - b +
    ((X.presheaf.map (homOfLE (inf_le_right : 𝒱.U0 ⊓ 𝒱.U1 ≤ 𝒱.U1)).op) a₁ -
      (X.presheaf.map (homOfLE (inf_le_left : 𝒱.U0 ⊓ 𝒱.U1 ≤ 𝒱.U0)).op) a₀) at ha
  refine ⟨W.topIso.inv b, 𝒱.U0.topIso.inv a₀, 𝒱.U1.topIso.inv a₁, ?_⟩
  apply (ConcreteCategory.bijective_of_isIso W.topIso.hom).1
  rw [map_sub, map_add, map_sub, map_pow, Iso.inv_hom_id_apply,
    topIso_hom_homOfLE_appTop, topIso_hom_homOfLE_appTop]
  rw [ha]
  abel

variable [CharP Γ((𝒱.U0 ⊓ 𝒱.U1).toScheme, ⊤) p]

include c in
/-- An original native Witt relation on the actual affine open schemes
lifts one step, keeping both local coefficients and their overlap primitive. -/
theorem exists_witt_open_relation_lift (n : ℕ)
    (b : TruncatedWittVector p n Γ((𝒱.U0 ⊓ 𝒱.U1).toScheme, ⊤))
    (a₀ : TruncatedWittVector p n Γ(𝒱.U0.toScheme, ⊤))
    (a₁ : TruncatedWittVector p n Γ(𝒱.U1.toScheme, ⊤))
    (hrel : TruncatedWittVector.map
        (frobenius Γ((𝒱.U0 ⊓ 𝒱.U1).toScheme, ⊤) p) b - b +
        TruncatedWittVector.map
          (X.homOfLE (inf_le_right : 𝒱.U0 ⊓ 𝒱.U1 ≤ 𝒱.U1)).appTop.hom a₁ -
        TruncatedWittVector.map
          (X.homOfLE (inf_le_left : 𝒱.U0 ⊓ 𝒱.U1 ≤ 𝒱.U0)).appTop.hom a₀ = 0) :
    ∃ (B : WittVector p Γ((𝒱.U0 ⊓ 𝒱.U1).toScheme, ⊤))
      (A₀ : WittVector p Γ(𝒱.U0.toScheme, ⊤))
      (A₁ : WittVector p Γ(𝒱.U1.toScheme, ⊤)),
      WittVector.truncate n B = b ∧ WittVector.truncate n A₀ = a₀ ∧
        WittVector.truncate n A₁ = a₁ ∧
          WittVector.truncate (n + 1)
            (WittVector.map (frobenius Γ((𝒱.U0 ⊓ 𝒱.U1).toScheme, ⊤) p) B - B +
              WittVector.map
                (X.homOfLE (inf_le_right : 𝒱.U0 ⊓ 𝒱.U1 ≤ 𝒱.U1)).appTop.hom A₁ -
              WittVector.map
                (X.homOfLE (inf_le_left : 𝒱.U0 ⊓ 𝒱.U1 ≤ 𝒱.U0)).appTop.hom A₀) = 0 := by
  obtain ⟨B, A₁, A₀, hB, hA₁, hA₀, hrel'⟩ := WittVector.exists_truncated_relation_lift
    (frobenius Γ((𝒱.U0 ⊓ 𝒱.U1).toScheme, ⊤) p)
    (X.homOfLE (inf_le_right : 𝒱.U0 ⊓ 𝒱.U1 ≤ 𝒱.U1)).appTop.hom
    (X.homOfLE (inf_le_left : 𝒱.U0 ⊓ 𝒱.U1 ≤ 𝒱.U0)).appTop.hom
    (fun a => by
      obtain ⟨b, a₀, a₁, ha⟩ := exists_artinSchreier_open_decomposition p 𝒱 c a
      exact ⟨b, a₁, a₀, ha⟩) n b a₁ a₀ hrel
  exact ⟨B, A₀, A₁, hB, hA₀, hA₁, hrel'⟩

end AlgebraicGeometry.Scheme.TwoAffineOpenCover

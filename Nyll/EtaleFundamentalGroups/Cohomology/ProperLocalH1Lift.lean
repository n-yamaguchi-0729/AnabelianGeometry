/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.Cohomology.ProperAffineWittCompatibilityLift
public import Nyll.EtaleFundamentalGroups.Cohomology.AffineWittH1OpenNaturality

/-!
# Compatible lifts of original local H¹ classes on a proper curve

Every original local class is represented by an actual affine Witt
coefficient. The proved open naturality turns overlap compatibility into
the actual coefficient relation. Properness lifts that relation, and the
proved truncation comparison returns compatible local H¹ lifts.

The next step is actual global H¹ gluing across the two opens.
-/

@[expose] public section

noncomputable section

namespace AlgebraicGeometry.Scheme.TwoAffineOpenCover

open CategoryTheory EtaleFundamentalGroups.Cohomology

variable {K : Type} [Field K] [IsAlgClosed K] (p : ℕ) [Fact p.Prime] [CharP K p]
  {X : Scheme} (𝒱 : X.TwoAffineOpenCover) (c : X ⟶ Spec (CommRingCat.of K))
  [IsProper c]
  [IsIntegral 𝒱.U0.toScheme] [IsNormalIntegral 𝒱.U0.toScheme]
  [IsIntegral 𝒱.U1.toScheme] [IsNormalIntegral 𝒱.U1.toScheme]
  [IsIntegral (𝒱.U0 ⊓ 𝒱.U1).toScheme] [IsNormalIntegral (𝒱.U0 ⊓ 𝒱.U1).toScheme]
  [CharP Γ(𝒱.U0.toScheme, ⊤) p] [CharP Γ(𝒱.U1.toScheme, ⊤) p]
  [CharP Γ((𝒱.U0 ⊓ 𝒱.U1).toScheme, ⊤) p]
  (Ω : Type) [Field Ω] [Algebra (𝒱.U0 ⊓ 𝒱.U1).toScheme.functionField Ω]
  [IsSepClosed Ω] [IsSepClosure (𝒱.U0 ⊓ 𝒱.U1).toScheme.functionField Ω]
  [CharP Ω p]

local instance : IsAffine 𝒱.U0.toScheme := 𝒱.isAffineOpen_U0
local instance : IsAffine 𝒱.U1.toScheme := 𝒱.isAffineOpen_U1
local instance : IsAffine (𝒱.U0 ⊓ 𝒱.U1).toScheme := 𝒱.isAffineOpen_inf
local instance (n : ℕ) : NeZero (p ^ n) := ⟨pow_ne_zero n (Fact.out : p.Prime).ne_zero⟩

include c Ω in
/-- Original compatible local cyclic classes lift one power of `p`, with
their original coefficient reductions and open restrictions. -/
theorem exists_compatible_localH1_lifts (n : ℕ)
    (c₀ : affineWittH1 𝒱.U0.toScheme p n) (c₁ : affineWittH1 𝒱.U1.toScheme p n)
    (hcompat :
      constantCohomologyPullback
          (X.homOfLE (inf_le_left : 𝒱.U0 ⊓ 𝒱.U1 ≤ 𝒱.U0)) (affineWittCoefficient p n) 1 c₀ =
        constantCohomologyPullback
          (X.homOfLE (inf_le_right : 𝒱.U0 ⊓ 𝒱.U1 ≤ 𝒱.U1)) (affineWittCoefficient p n) 1 c₁) :
    let α : affineWittCoefficient p (n + 1) ⟶ affineWittCoefficient p n :=
      AddCommGrpCat.ofHom
        (ZMod.castHom (pow_dvd_pow p (Nat.le_succ n)) (ZMod (p ^ n))).toAddMonoidHom
    ∃ (C₀ : affineWittH1 𝒱.U0.toScheme p (n + 1))
      (C₁ : affineWittH1 𝒱.U1.toScheme p (n + 1)),
      Sheaf.H.map.{0}
        ((constantSheaf 𝒱.U0.toScheme.smallEtaleTopology AddCommGrpCat.{0}).map α) 1 C₀ = c₀ ∧
      Sheaf.H.map.{0}
        ((constantSheaf 𝒱.U1.toScheme.smallEtaleTopology AddCommGrpCat.{0}).map α) 1 C₁ = c₁ ∧
      constantCohomologyPullback
          (X.homOfLE (inf_le_left : 𝒱.U0 ⊓ 𝒱.U1 ≤ 𝒱.U0)) (affineWittCoefficient p (n + 1)) 1 C₀ =
        constantCohomologyPullback
          (X.homOfLE (inf_le_right : 𝒱.U0 ⊓ 𝒱.U1 ≤ 𝒱.U1))
            (affineWittCoefficient p (n + 1)) 1 C₁ := by
  intro α
  let W := (𝒱.U0 ⊓ 𝒱.U1).toScheme
  let j₀ := X.homOfLE (inf_le_left : 𝒱.U0 ⊓ 𝒱.U1 ≤ 𝒱.U0)
  let j₁ := X.homOfLE (inf_le_right : 𝒱.U0 ⊓ 𝒱.U1 ≤ 𝒱.U1)
  let τ₀ := j₀.functionFieldRingEquivOfIsOpenImmersion
  let τ₁ := j₁.functionFieldRingEquivOfIsOpenImmersion
  let : Algebra 𝒱.U0.toScheme.functionField Ω := GaloisCohomology.fieldIsoClosureAlgebra τ₀
  have : IsSepClosure 𝒱.U0.toScheme.functionField Ω :=
    GaloisCohomology.fieldIsoClosure_isSepClosure τ₀
  let : Algebra 𝒱.U1.toScheme.functionField Ω := GaloisCohomology.fieldIsoClosureAlgebra τ₁
  have : IsSepClosure 𝒱.U1.toScheme.functionField Ω :=
    GaloisCohomology.fieldIsoClosure_isSepClosure τ₁
  obtain ⟨a₀, ha₀⟩ := affineWittCohomologyClass_surjective 𝒱.U0.toScheme Ω p n c₀
  obtain ⟨a₁, ha₁⟩ := affineWittCohomologyClass_surjective 𝒱.U1.toScheme Ω p n c₁
  have hcoeff : affineWittCohomologyClass W Ω p n
      (TruncatedWittVector.map j₀.appTop.hom a₀) =
        affineWittCohomologyClass W Ω p n (TruncatedWittVector.map j₁.appTop.hom a₁) := by
    rw [affineWittCohomologyClass_openImmersion j₀ Ω p n,
      affineWittCohomologyClass_openImmersion j₁ Ω p n, ha₀, ha₁]
    exact hcompat
  obtain ⟨A₀, A₁, hA₀, hA₁, hcompat'⟩ :=
    exists_compatible_affineWitt_lifts p 𝒱 c Ω n a₀ a₁ hcoeff
  refine ⟨affineWittCohomologyClass 𝒱.U0.toScheme Ω p (n + 1) A₀,
    affineWittCohomologyClass 𝒱.U1.toScheme Ω p (n + 1) A₁, ?_, ?_, ?_⟩
  · rw [← affineWittCohomologyClass_truncate 𝒱.U0.toScheme Ω p n (Nat.le_succ n), hA₀]
    exact ha₀
  · rw [← affineWittCohomologyClass_truncate 𝒱.U1.toScheme Ω p n (Nat.le_succ n), hA₁]
    exact ha₁
  · exact (affineWittCohomologyClass_openImmersion j₀ Ω p (n + 1) A₀).symm.trans
      (hcompat'.trans (affineWittCohomologyClass_openImmersion j₁ Ω p (n + 1) A₁))

end AlgebraicGeometry.Scheme.TwoAffineOpenCover

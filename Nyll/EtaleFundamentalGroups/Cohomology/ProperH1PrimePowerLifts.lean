/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.Cohomology.ProperGeometricLocalH1Lift
public import Nyll.EtaleCohomology.Classical.ConstantH1OpenCoverGluing
public import Nyll.EtaleFundamentalGroups.Cohomology.FiniteH1PullbackIdentity
public import Nyll.EtaleFundamentalGroups.GeometricFiber.OpenImmersionSurjective

/-!
# Actual proper cyclic H¹ lifts

Properness corrects the original overlap Witt relation. Actual constant
cohomology gluing gives a global lift. Reduction is identified with the
original global class using the proved injectivity of restriction to a
nonempty open of the original normal scheme.
-/

@[expose] public section

noncomputable section

open CategoryTheory EtaleFundamentalGroups.Cohomology

namespace AlgebraicGeometry.Scheme.TwoAffineOpenCover

variable {K : Type} [Field K] [IsAlgClosed K] (p : ℕ) [Fact p.Prime] [CharP K p]
  {X : Scheme} [IsIntegral X] [IsNormalIntegral X] [IsLocallyNoetherian X]
  (𝒱 : X.TwoAffineOpenCover) (c : X ⟶ Spec (CommRingCat.of K))
  [IsProper c] [Nonempty 𝒱.U0] [Nonempty 𝒱.U1]

local instance (n : ℕ) : NeZero (p ^ n) := ⟨pow_ne_zero n (Fact.out : p.Prime).ne_zero⟩

include 𝒱 c in
/-- Coefficient reduction on the original proper H¹ is surjective in the
characteristic prime; the actual finite cover and all local data are retained. -/
theorem primePowerH1_reduction_surjective (n : ℕ) :
    Function.Surjective (Sheaf.H.map.{0}
      ((constantSheaf X.smallEtaleTopology AddCommGrpCat.{0}).map
        (AddCommGrpCat.ofHom
          (ZMod.castHom (pow_dvd_pow p (Nat.le_succ n)) (ZMod (p ^ n))).toAddMonoidHom)) 1) := by
  have : Nonempty (𝒱.U0 ⊓ 𝒱.U1 : X.Opens) := by
    obtain ⟨x₀⟩ := (inferInstance : Nonempty 𝒱.U0)
    obtain ⟨x₁⟩ := (inferInstance : Nonempty 𝒱.U1)
    obtain ⟨x, hx⟩ := nonempty_preirreducible_inter 𝒱.U0.isOpen 𝒱.U1.isOpen
      ⟨x₀.val, x₀.property⟩ ⟨x₁.val, x₁.property⟩
    exact ⟨⟨x, hx⟩⟩
  let W := (𝒱.U0 ⊓ 𝒱.U1).toScheme
  let Ω := SeparableClosure W.functionField
  let η : Spec (.of Ω) ⟶ W :=
    Spec.map (CommRingCat.ofHom (algebraMap W.functionField Ω)) ≫
      W.fromSpecStalk (genericPoint W)
  let j₀ := X.homOfLE (inf_le_left : 𝒱.U0 ⊓ 𝒱.U1 ≤ 𝒱.U0)
  let j₁ := X.homOfLE (inf_le_right : 𝒱.U0 ⊓ 𝒱.U1 ≤ 𝒱.U1)
  let A := affineWittCoefficient p n
  let B := affineWittCoefficient p (n + 1)
  let α : B ⟶ A := AddCommGrpCat.ofHom
    (ZMod.castHom (pow_dvd_pow p (Nat.le_succ n)) (ZMod (p ^ n))).toAddMonoidHom
  intro a
  let a₀ := constantCohomologyPullback 𝒱.U0.ι A 1 a
  let a₁ := constantCohomologyPullback 𝒱.U1.ι A 1 a
  have hab : constantCohomologyPullback j₀ A 1 a₀ =
      constantCohomologyPullback j₁ A 1 a₁ := by
    change constantCohomologyPullback j₀ A 1 (constantCohomologyPullback 𝒱.U0.ι A 1 a) =
      constantCohomologyPullback j₁ A 1 (constantCohomologyPullback 𝒱.U1.ι A 1 a)
    rw [← constantFiniteH1Pullback_comp j₀ 𝒱.U0.ι η A a,
      ← constantFiniteH1Pullback_comp j₁ 𝒱.U1.ι η A a,
      Scheme.homOfLE_ι, Scheme.homOfLE_ι]
  obtain ⟨b₀, b₁, hb₀, hb₁, hglue⟩ :=
    exists_geometric_compatible_localH1_lifts p 𝒱 c n a₀ a₁ hab
  obtain ⟨b, hb0, hb1⟩ := EtaleCohomology.exists_constantCohomology_twoOpen_gluing
    𝒱.U0 𝒱.U1 𝒱.sup_eq_top B 1 b₀ b₁ hglue
  refine ⟨b, ?_⟩
  apply constantFiniteH1Pullback_injective_of_fundamentalGroupHom_surjective
    𝒱.U0.ι (η ≫ j₀) A
    (FiniteEtale.fundamentalGroupHom_surjective_of_isOpenImmersion 𝒱.U0.ι (η ≫ j₀))
  change constantCohomologyPullback 𝒱.U0.ι A 1
      (Sheaf.H.map.{0} ((constantSheaf X.smallEtaleTopology AddCommGrpCat.{0}).map α) 1 b) = a₀
  rw [← constantCohomologyPullback_naturality 𝒱.U0.ι B A α 1 b, hb0]
  exact hb₀

end AlgebraicGeometry.Scheme.TwoAffineOpenCover

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.Cohomology.ProperLocalH1Lift
public import Nyll.SchemeTheory.Normalization.Normal

/-!
# Proper local H¹ lifting from original geometric hypotheses

Normality and integrality restrict to the actual nonempty opens. The
original structural morphism supplies characteristic `p` on their actual
section rings and function field, and an actual separable closure supplies
the common generic source. None of these local inputs remains an extra
hypothesis in the geometric lifting theorem.
-/

@[expose] public section

noncomputable section

namespace AlgebraicGeometry.Scheme.TwoAffineOpenCover

open CategoryTheory EtaleFundamentalGroups.Cohomology

variable {K : Type} [Field K] [IsAlgClosed K] (p : ℕ) [Fact p.Prime] [CharP K p]
  {X : Scheme} [IsIntegral X] [IsNormalIntegral X]
  (𝒱 : X.TwoAffineOpenCover) (c : X ⟶ Spec (CommRingCat.of K))
  [IsProper c] [Nonempty 𝒱.U0] [Nonempty 𝒱.U1]

include c in
/-- The actual geometric hypotheses supply all local ring and source
conditions for compatible cyclic H¹ lifting on a proper two-affine cover. -/
theorem exists_geometric_compatible_localH1_lifts (n : ℕ)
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
  have : Nonempty (𝒱.U0 ⊓ 𝒱.U1 : X.Opens) := by
    obtain ⟨x₀⟩ := (inferInstance : Nonempty 𝒱.U0)
    obtain ⟨x₁⟩ := (inferInstance : Nonempty 𝒱.U1)
    obtain ⟨x, hx⟩ := nonempty_preirreducible_inter 𝒱.U0.isOpen 𝒱.U1.isOpen
      ⟨x₀.val, x₀.property⟩ ⟨x₁.val, x₁.property⟩
    exact ⟨⟨x, hx⟩⟩
  let kSection (U : X.Opens) : K →+* Γ(U.toScheme, ⊤) :=
    (U.ι ≫ c).appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom
  have hchar (U : X.Opens) [Nonempty U] : CharP Γ(U.toScheme, ⊤) p :=
    charP_of_injective_ringHom (kSection U).injective p
  have : CharP Γ(𝒱.U0.toScheme, ⊤) p := hchar 𝒱.U0
  have : CharP Γ(𝒱.U1.toScheme, ⊤) p := hchar 𝒱.U1
  have : CharP Γ((𝒱.U0 ⊓ 𝒱.U1).toScheme, ⊤) p := hchar (𝒱.U0 ⊓ 𝒱.U1)
  let W := (𝒱.U0 ⊓ 𝒱.U1).toScheme
  let kField : K →+* W.functionField :=
    (Scheme.ΓSpecIso W.functionField).hom.hom.comp
      ((W.fromSpecStalk (genericPoint W)).appTop.hom.comp (kSection (𝒱.U0 ⊓ 𝒱.U1)))
  have : CharP W.functionField p := charP_of_injective_ringHom kField.injective p
  exact exists_compatible_localH1_lifts p 𝒱 c (SeparableClosure W.functionField) n c₀ c₁ hcompat

end AlgebraicGeometry.Scheme.TwoAffineOpenCover

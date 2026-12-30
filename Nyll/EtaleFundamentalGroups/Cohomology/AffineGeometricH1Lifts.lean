/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.Cohomology.AffineWittCohomologyKernel

/-!
# Actual affine cyclic H¹ lifts from a characteristic-p structural map

The original structural map supplies characteristic on the affine section
ring and function field; the actual separable closure supplies the generic
source. The existing affine Witt classification then gives original derived
H¹ lifts without a separate source or local-ring assumption.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace EtaleFundamentalGroups.Cohomology

variable {K : Type} [Field K] (p : ℕ) [Fact p.Prime] [CharP K p]
  (X : Scheme) [IsAffine X] [IsIntegral X] [IsNormalIntegral X]
  (c : X ⟶ Spec (CommRingCat.of K))

local instance (n : ℕ) : NeZero (p ^ n) := ⟨pow_ne_zero n (Fact.out : p.Prime).ne_zero⟩

include c in
/-- Actual finite cyclic H¹ reduction is surjective on the original normal affine scheme. -/
theorem affine_primePowerH1_reduction_surjective (n : ℕ) :
    Function.Surjective (Sheaf.H.map.{0}
      ((constantSheaf X.smallEtaleTopology AddCommGrpCat.{0}).map
        (AddCommGrpCat.ofHom
          (ZMod.castHom (pow_dvd_pow p (Nat.le_succ n)) (ZMod (p ^ n))).toAddMonoidHom)) 1) := by
  let kSection : K →+* Γ(X, ⊤) :=
    c.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom
  have : CharP Γ(X, ⊤) p := charP_of_injective_ringHom kSection.injective p
  let kField : K →+* X.functionField :=
    (Scheme.ΓSpecIso X.functionField).hom.hom.comp
      ((X.fromSpecStalk (genericPoint X)).appTop.hom.comp kSection)
  have : CharP X.functionField p := charP_of_injective_ringHom kField.injective p
  let Ω := SeparableClosure X.functionField
  intro a
  obtain ⟨b, hb⟩ := affineWittCohomologyClass_surjective X Ω p n a
  obtain ⟨B, hB⟩ := TruncatedWittVector.truncate_surjective (Nat.le_succ n) b
  refine ⟨affineWittCohomologyClass X Ω p (n + 1) B, ?_⟩
  exact (affineWittCohomologyClass_truncate X Ω p n (Nat.le_succ n) B).symm.trans
    ((congrArg (affineWittCohomologyClass X Ω p n) hB).trans hb)

end EtaleFundamentalGroups.Cohomology

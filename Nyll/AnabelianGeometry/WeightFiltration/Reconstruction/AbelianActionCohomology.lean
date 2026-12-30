/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.Cohomology.GroupCharacterTransport
public import Nyll.EtaleFundamentalGroups.GeometricFiber.AbelianActionTransport

/-!
# Trivial abelian action and degree-one cohomology

Every continuous ℓ-adic character factors through the full topological
abelianization. Pointed naturality thus identifies the pullback on integral
and rational H¹, with no requirement that the endomorphism fix a point.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.PreGaloisCategory AlgebraicGeometry
open AlgebraicGeometry.FiniteEtale ProCGroups.Abelian
open EtaleCohomology.Classical EtaleFundamentalGroups.Cohomology

namespace AnabelianGeometry.WeightFiltration

universe u

/-- A trivial action on the full abelianization induces identity pullback on H¹. -/
theorem rationalH1Pullback_eq_one_of_fullAbelianAction_eq_id
    {C : Scheme.{u}} [ConnectedSpace C] (v : C ⟶ C)
    {Ω : Type u} [Field Ω] [IsSepClosed Ω] (x : Spec (.of Ω) ⟶ C)
    (t : fiber (x ≫ v) ≅ fiber x)
    (hAb : TopologicalAbelianization.map
        ((ContinuousMonoidHom.ofClass (continuousConjAut t)).comp
          (fundamentalGroupHom v x)) =
      ContinuousMonoidHom.id (TopologicalAbelianization π₁ᵉᵗ(x)))
    (ℓ : ℕ) [Fact ℓ.Prime] :
    rationalEllAdicCohomologyPullback ℓ v 1 = 1 := by
  let s := pullbackFiberIso v x ≪≫ t
  have hint : ellAdicCohomologyPullback ℓ v 1 = 1 := by
    apply LinearMap.ext
    intro a
    apply (ellAdicH1PadicCharacterLinearEquiv x ℓ).injective
    rw [ellAdicH1Character_pointedPullback v x x s ℓ]
    let χ := (ellAdicH1PadicCharacterLinearEquiv x ℓ a).toMul
    apply ContinuousMonoidHom.ext
    intro g
    change χ (autHomOfCompIso (FiniteEtale.pullback v) s g) = χ g
    have hv : autHomOfCompIso (FiniteEtale.pullback v) s g =
        continuousConjAut t (fundamentalGroupHom v x g) := by
      change (pullbackFiberIso v x ≪≫ t).conjAut _ =
        t.conjAut ((pullbackFiberIso v x).conjAut _)
      exact Iso.trans_conjAut _ _ _
    rw [hv]
    have hg : TopologicalAbelianization.mk π₁ᵉᵗ(x)
        (continuousConjAut t (fundamentalGroupHom v x g)) =
        TopologicalAbelianization.mk π₁ᵉᵗ(x) g :=
      DFunLike.congr_fun hAb (TopologicalAbelianization.mk π₁ᵉᵗ(x) g)
    have hχ := congrArg (TopologicalAbelianization.lift χ) hg
    simpa only [TopologicalAbelianization.lift_apply_mk] using hχ
  change (ellAdicCohomologyPullback ℓ v 1).baseChange ℚ_[ℓ] = 1
  rw [hint]
  exact LinearMap.baseChange_one (R := ℤ_[ℓ]) (M := ellAdicCohomology C ℓ 1)

end AnabelianGeometry.WeightFiltration

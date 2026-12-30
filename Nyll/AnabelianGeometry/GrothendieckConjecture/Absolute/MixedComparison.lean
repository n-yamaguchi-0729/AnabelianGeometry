/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.AnabelianGeometry.GrothendieckConjecture.Absolute.MixedProjection

/-! # Absolute mixed comparisons with the recovered field of definition -/

public section

universe u

open AlgebraicGeometry AlgebraicGeometry.FiniteEtale CategoryTheory
open CategoryTheory.PreGaloisCategory
open ProCGroups.Abelian.MixedAbelianProSigma

namespace AnabelianGeometry.Absolute

/-- The unmarked isomorphism determines the arithmetic quotient and becomes a
comparison over the source field after changing the target structure map.
The new target point may be chosen after recovering the field map. -/
theorem mixedComparison (σ : Set ℕ)
    (k A l B : Type u) [Field k] [Field l] [Field A] [Field B]
    [CharZero k] [CharZero l] [Field.FG k] [Field.FG l]
    [Algebra k A] [Algebra l B] [IsSepClosure k A] [IsSepClosure l B]
    [IsAlgClosed A] [IsAlgClosed B]
    {X Y : Scheme.{u}}
    (f : X ⟶ Spec (.of k)) (g : Y ⟶ Spec (.of l))
    [GeometricallyConnected f] [GeometricallyConnected g]
    {Ω Ω' : Type u} [Field Ω] [Field Ω'] [IsSepClosed Ω] [IsSepClosed Ω']
    (x : Spec (.of Ω) ⟶ X) (y : Spec (.of Ω') ⟶ Y) :
    let p := arithmeticFundamentalGroupHom k A f x
    let q := arithmeticFundamentalGroupHom l B g y
    ∀ e : ArithmeticQuotient σ p.ker ≃ₜ* ArithmeticQuotient σ q.ker,
    ∃! φ : Gal(A/k) ≃ₜ* Gal(B/l),
      (∀ z, φ (arithmeticProjection σ p z) = arithmeticProjection σ q (e z)) ∧
      ∀ (g' : Y ⟶ Spec (.of k)), g' = changeField (base φ) g →
        ∀ {Θ : Type u} [Field Θ] [IsSepClosed Θ] (y' : Spec (.of Θ) ⟶ Y),
        let r := arithmeticFundamentalGroupHom k A g' y'
        ∃ t : fiber y ≅ fiber y', ∃ b : ArithmeticQuotient σ q.ker ≃ₜ* ArithmeticQuotient σ r.ker,
          (∀ z, b (arithmeticMk σ q.ker z) =
            arithmeticMk σ r.ker (continuousConjAut t z)) ∧
          ∀ z, arithmeticProjection σ r (b (e z)) = arithmeticProjection σ p z := by
  intro p q e
  have : ConnectedSpace X := GeometricallyConnected.connectedSpace_of_subsingleton f
  have : ConnectedSpace Y := GeometricallyConnected.connectedSpace_of_subsingleton g
  obtain ⟨φ, he, hu⟩ := uniqueMixedGalois σ p q
    (arithmeticFundamentalGroupHom_surjective k A f x)
    (arithmeticFundamentalGroupHom_surjective l B g y) e
  refine ⟨φ, ⟨he, ?_⟩, fun ψ hψ ↦ hu ψ hψ.1⟩
  intro g' hg Θ _ _ y' r
  have : GeometricallyConnected g' := hg.symm ▸ inferInstanceAs
    (GeometricallyConnected (changeField (base φ) g))
  obtain ⟨t, ht⟩ := exists_base_path φ g g' hg y y'
  exact ⟨t, repointMixed σ p q e φ he r (continuousConjAut t) ht⟩

end AnabelianGeometry.Absolute

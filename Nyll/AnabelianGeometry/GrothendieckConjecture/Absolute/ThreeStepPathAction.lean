/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.AnabelianGeometry.GrothendieckConjecture.Absolute.ArithmeticPaths
public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.ThreeStepQuotients.ThreeStepOriginalGeometricAction

/-! # Path independence of the geometric abelian action in the three-step case -/

public section

open AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open CategoryTheory CategoryTheory.Limits CategoryTheory.PreGaloisCategory
open ProCGroups.Abelian.MixedAbelianProSigma
open AnabelianGeometry.ArithmeticIsomorphisms

namespace AnabelianGeometry.Absolute

universe u

variable (k K : Type u) [Field k] [Field K] [CharZero k] [Field.FG k]
  [Algebra k K] [IsSepClosure k K] [IsAlgClosed K]
  {X Y : Scheme.{u}} [CompactSpace X] [QuasiSeparatedSpace X]
  [CompactSpace Y] [QuasiSeparatedSpace Y]
  (f : X ⟶ Spec (.of k)) (g : Y ⟶ Spec (.of k)) [GeometricallyConnected g]
  [ConnectedSpace (pullback (Spec.algebraMap k K) f : Scheme)]
  [ConnectedSpace (pullback (Spec.algebraMap k K) g : Scheme)]
  {Ω Λ Θ : Type u} [Field Ω] [IsSepClosed Ω] [Field Λ] [IsSepClosed Λ] [Field Θ]
  (x : Spec (.of Ω) ⟶ pullback (Spec.algebraMap k K) f)
  (y : Spec (.of Λ) ⟶ pullback (Spec.algebraMap k K) g)
  (y₀ : Spec (.of Θ) ⟶ Y) (σ : Set ℕ)

local notation "πX" => arithmeticFundamentalGroupHom k K f
  (x ≫ pullback.snd (Spec.algebraMap k K) f)
local notation "y₁" => (y ≫ pullback.snd (Spec.algebraMap k K) g)
local notation "πY" => arithmeticFundamentalGroupHom k K g y₁

/-- Two arithmetic paths realizing the recovered base change for a three-step isomorphism
induce the same map on the full geometric abelianization. -/
theorem threeStepAction_eq_at_paths
    (D : Subgroup π₁ᵉᵗ(y₀)) [D.Normal]
    (e : ArithmeticThreeStepQuotient (πX).ker ≃ₜ* ArithmeticThreeStepQuotient D)
    (s t : fiber y₀ ≅ fiber y₁)
    (a b : ArithmeticThreeStepQuotient D ≃ₜ* ArithmeticThreeStepQuotient (πY).ker)
    (hs : ∀ z, a (arithmeticThreeStepMk D z) =
      arithmeticThreeStepMk (πY).ker (continuousConjAut s z))
    (ht : ∀ z, b (arithmeticThreeStepMk D z) =
      arithmeticThreeStepMk (πY).ker (continuousConjAut t z))
    (ha : ∀ z, arithmeticThreeStepProjection πY (a (e z)) = arithmeticThreeStepProjection πX z)
    (hb : ∀ z, arithmeticThreeStepProjection πY (b (e z)) = arithmeticThreeStepProjection πX z) :
    geometricAbelianActionOfThreeStepOuter k K f g x y σ
        (OuterEquiv.mk ⟨e.trans a, ha⟩) =
      geometricAbelianActionOfThreeStepOuter k K f g x y σ
        (OuterEquiv.mk ⟨e.trans b, hb⟩) := by
  have h := outerEquiv_eq_at_arithmetic_paths k K g y₀ y₁
    (arithmeticThreeStepProjection πX) (arithmeticThreeStepProjection πY)
    (arithmeticThreeStepMk D) (arithmeticThreeStepMk (πY).ker)
    (QuotientGroup.mk'_surjective (arithmeticThirdDerived D)) (fun _ => rfl)
    e s t a b hs ht ha hb
  exact congrArg (geometricAbelianActionOfThreeStepOuter k K f g x y σ) h

end AnabelianGeometry.Absolute

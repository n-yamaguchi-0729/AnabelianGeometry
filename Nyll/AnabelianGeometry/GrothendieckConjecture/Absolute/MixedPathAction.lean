/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.AnabelianGeometry.GrothendieckConjecture.Absolute.ArithmeticPaths
public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.MarkedQuotients.MixedOuterGeometricAction

/-! # Path independence of the geometric abelian action in the mixed case -/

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

/-- Two arithmetic paths realizing the recovered base change for a mixed isomorphism
induce the same map on the full geometric abelianization. -/
theorem mixedAction_eq_at_paths
    (D : Subgroup π₁ᵉᵗ(y₀)) [D.Normal] [CompactSpace D]
    (e : ArithmeticQuotient σ (πX).ker ≃ₜ* ArithmeticQuotient σ D)
    (s t : fiber y₀ ≅ fiber y₁)
    (a b : ArithmeticQuotient σ D ≃ₜ* ArithmeticQuotient σ (πY).ker)
    (hs : ∀ z, a (arithmeticMk σ D z) = arithmeticMk σ (πY).ker (continuousConjAut s z))
    (ht : ∀ z, b (arithmeticMk σ D z) = arithmeticMk σ (πY).ker (continuousConjAut t z))
    (ha : ∀ z, arithmeticProjection σ πY (a (e z)) = arithmeticProjection σ πX z)
    (hb : ∀ z, arithmeticProjection σ πY (b (e z)) = arithmeticProjection σ πX z) :
    geometricAbelianEquivOfMixed k K f g x y σ (e.trans a) ha =
      geometricAbelianEquivOfMixed k K f g x y σ (e.trans b) hb := by
  have h := outerEquiv_eq_at_arithmetic_paths k K g y₀ y₁
    (arithmeticProjection σ πX) (arithmeticProjection σ πY)
    (arithmeticMk σ D) (arithmeticMk σ (πY).ker)
    (QuotientGroup.mk'_surjective (arithmeticKernel σ D)) (fun _ => rfl)
    e s t a b hs ht ha hb
  exact congrArg (geometricAbelianActionOfMixedOuter k K f g x y σ) h

end AnabelianGeometry.Absolute

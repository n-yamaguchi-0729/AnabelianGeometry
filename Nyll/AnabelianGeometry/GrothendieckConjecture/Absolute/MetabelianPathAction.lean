/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.AnabelianGeometry.GrothendieckConjecture.Absolute.ArithmeticPaths
public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.MarkedQuotients.MixedOuterGeometricAction
public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.MetabelianQuotients.MetabelianMixedOuter

/-! # Path independence of the geometric abelian action in the metabelian case -/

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

/-- Two arithmetic paths realizing the recovered base change for a metabelian isomorphism
induce the same map on the full geometric abelianization. -/
theorem metabelianAction_eq_at_paths
    (D : Subgroup π₁ᵉᵗ(y₀)) [D.Normal]
    (e : ArithmeticMetabelianQuotient (πX).ker ≃ₜ* ArithmeticMetabelianQuotient D)
    (s t : fiber y₀ ≅ fiber y₁)
    (a b : ArithmeticMetabelianQuotient D ≃ₜ* ArithmeticMetabelianQuotient (πY).ker)
    (hs : ∀ z, a (arithmeticMetabelianMk D z) =
      arithmeticMetabelianMk (πY).ker (continuousConjAut s z))
    (ht : ∀ z, b (arithmeticMetabelianMk D z) =
      arithmeticMetabelianMk (πY).ker (continuousConjAut t z))
    (ha : ∀ z, arithmeticMetabelianProjection πY (a (e z)) = arithmeticMetabelianProjection πX z)
    (hb : ∀ z, arithmeticMetabelianProjection πY (b (e z)) = arithmeticMetabelianProjection πX z) :
    geometricAbelianEquivOfMixed k K f g x y σ
        (mixedEquivOfMetabelian σ πX πY (e.trans a) ha)
        (mixedEquivOfMetabelian_over_base σ πX πY (e.trans a) ha) =
      geometricAbelianEquivOfMixed k K f g x y σ
        (mixedEquivOfMetabelian σ πX πY (e.trans b) hb)
        (mixedEquivOfMetabelian_over_base σ πX πY (e.trans b) hb) := by
  have h := outerEquiv_eq_at_arithmetic_paths k K g y₀ y₁
    (arithmeticMetabelianProjection πX) (arithmeticMetabelianProjection πY)
    (arithmeticMetabelianMk D) (arithmeticMetabelianMk (πY).ker)
    (QuotientGroup.mk'_surjective (arithmeticSecondDerived D)) (fun _ => rfl)
    e s t a b hs ht ha hb
  exact congrArg (geometricAbelianActionOfMixedOuter k K f g x y σ)
    (congrArg (OuterEquiv.mixedOfMetabelian σ πX πY) h)

end AnabelianGeometry.Absolute

/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.Curve.AllPlaces
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.Fields.GeometricConstantCurveModel
public import Nyll.AnabelianGeometry.FunctionField.PrincipalUnitAdditivity

/-! # Additive reconstruction over the algebraic constants -/

public section

namespace Nyll.NeukirchUchida.Positive

open FunctionField AlgebraicCurve
open AnabelianGeometry.FunctionField

private theorem algebraic_composite (E S A : Type*) [Field E] [Field S] [Field A]
    [Algebra E S] [Algebra S A] [Algebra.IsAlgebraic E S] [Algebra.IsAlgebraic S A] :
    let _ : Algebra E A := ((algebraMap S A).comp (algebraMap E S)).toAlgebra
    Algebra.IsAlgebraic E A := by
  intro algEA
  have : IsScalarTower E S A := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  exact Algebra.IsAlgebraic.trans E S A

local notation "Places" F:max => {V : ValuationSubring F // V ≠ ⊤}

variable {K L S T : Type*} [Field K] [Field L] [Field S] [Field T]
    [Algebra K S] [Algebra L T] [IsGalois K S] [IsGalois L T]
    [IsSepClosed S] [IsSepClosed T] (k l : Type*) [Field k] [Field l] [Finite k] [Finite l]
    [Algebra k K] [Algebra l L] [Algebra k S] [Algebra l T]
    [IsScalarTower k K S] [IsScalarTower l L T]
    [Algebra (RatFunc k) K] [Algebra (RatFunc l) L]
    [IsScalarTower k (RatFunc k) K] [IsScalarTower l (RatFunc l) L]
    [FunctionField k K] [FunctionField l L]
    {A B : Type*} [Field A] [Field B] [Algebra S A] [Algebra T B]
    [Algebra.IsAlgebraic S A] [Algebra.IsAlgebraic T B]
    (φ : Gal(S/K) ≃ₜ* Gal(T/L)) (f : S ≃* T)
    (he : ∀ g x, f (g x) = φ g (f x))
    {e : Places A ≃ Places B}
    (hm : PreservesPlaces e (algebraMap S A) (algebraMap T B) f)

local notation "G" => IntermediateField.adjoin K (separableClosure k S : Set S)
local notation "H" => IntermediateField.adjoin L (separableClosure l T : Set T)
local notation "C" => separableClosure k S
local notation "D" => separableClosure l T

include hm in
/-- On the composita with the full algebraic constant fields the
multiplication satisfies Tamagawa's additivity criterion. -/
theorem geometricMultiplication_add (x y : G) :
    geometricMultiplication k l φ f he (x + y) =
      geometricMultiplication k l φ f he x + geometricMultiplication k l φ f he y := by
  let _ : Algebra C G := constantAlgebra (K := K) C
  let _ : Algebra D H := constantAlgebra (K := L) D
  let _ : Algebra G A := ((algebraMap S A).comp (algebraMap G S)).toAlgebra
  let _ : Algebra H B := ((algebraMap T B).comp (algebraMap H T)).toAlgebra
  have : Algebra.IsAlgebraic G A := algebraic_composite G S A
  have : Algebra.IsAlgebraic H B := algebraic_composite H T B
  have : IsAlgClosed C := geometricConstantField_isAlgClosed k S
  have : IsAlgClosed D := geometricConstantField_isAlgClosed l T
  have : IsCurveOver C G := geometricConstantExtension_isCurveOver k K S
  have : IsCurveOver D H := geometricConstantExtension_isCurveOver l L T
  have : Algebra.EssFiniteType C G := geometricConstantExtension_essFiniteType k K S
  have : Algebra.EssFiniteType D H := geometricConstantExtension_essFiniteType l L T
  obtain ⟨t, ht, hd, hs⟩ := IsCurveOver.exists_separating_transcendental (K := C) (F := G)
  obtain ⟨z, _, hz, _⟩ := IsCurveOver.exists_separating_transcendental (K := D) (F := H)
  let r := geometricMultiplication k l φ f he
  have hr : PreservesPlaces e (algebraMap G A) (algebraMap H B) r :=
    hm.restrict fun a ↦ ⟨a, rfl, rfl⟩
  obtain ⟨p, hp, hu⟩ := hr.descend (geometric_place (k := k) (S := S) t)
    (geometric_place (k := l) (S := T) z)
  obtain ⟨v⟩ := nonempty_place_of_transcendental_of_finiteDimensional C t ht hd
  have : Infinite (Place C G) := IsCurveOver.infinite_places v
  have hcard : 3 ≤ (Set.univ : Set (Place C G)).encard := by
    rw [Set.infinite_univ.encard_eq]
    exact le_top
  exact tamagawa_additivity r p hp Set.univ hcard (fun v _ a ↦ (hu v a).symm) x y

include k l he hm in
/-- Additivity on the original field follows by restriction from the
geometric compositum. -/
theorem map_add_base (x y : K) :
    f (algebraMap K S (x + y)) = f (algebraMap K S x) + f (algebraMap K S y) := by
  have h := geometricMultiplication_add k l φ f he hm (algebraMap K G x) (algebraMap K G y)
  rw [← map_add] at h
  exact congrArg (fun z : H ↦ (z : T)) h

end Nyll.NeukirchUchida.Positive

/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.Curve.GeometricAddition
public import Nyll.NeukirchUchida.MatchedOpen
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.Fields.FiniteExtensionCurve

/-! # From geometric addition to the whole separable closure -/

public section

namespace Nyll.NeukirchUchida.Positive

open GaloisLevel ClassFieldTheory.FunctionField

local notation "Places" F:max => {V : ValuationSubring F // V ≠ ⊤}

variable {K L S T : Type*} [Field K] [Field L] [Field S] [Field T]
    [Algebra K S] [Algebra L T] [IsGalois K S] [IsGalois L T]
    [IsSepClosed S] [IsSepClosed T] (k l : Type*) [Field k] [Field l] [Finite k] [Finite l]
    [Algebra k K] [Algebra l L] [Algebra (RatFunc k) K] [Algebra (RatFunc l) L]
    [IsScalarTower k (RatFunc k) K] [IsScalarTower l (RatFunc l) L]
    [_root_.FunctionField k K] [_root_.FunctionField l L]
    {A B : Type*} [Field A] [Field B] [Algebra S A] [Algebra T B]
    [Algebra.IsAlgebraic S A] [Algebra.IsAlgebraic T B]
    (φ : Gal(S/K) ≃ₜ* Gal(T/L)) (f : S ≃* T)
    (he : ∀ g x, f (g x) = φ g (f x))
    {e : Places A ≃ Places B}
    (hm : PreservesPlaces e (algebraMap S A) (algebraMap T B) f)

include k l he hm in
/-- Every pair of elements lies in a common finite Galois level.
The geometric argument over that level proves the full additive law. -/
theorem map_add_levels (a b : S) : f (a + b) = f a + f b := by
  classical
  let D := FiniteGaloisIntermediateField.adjoin K ({a, b} : Set S)
  obtain ⟨C, m⟩ := exists_match φ D
  let _ : Algebra k D := ((algebraMap K D).comp (algebraMap k K)).toAlgebra
  let _ : Algebra l C := ((algebraMap L C).comp (algebraMap l L)).toAlgebra
  have : IsScalarTower k K D := IsScalarTower.of_algebraMap_eq (fun _ ↦ rfl)
  have : IsScalarTower l L C := IsScalarTower.of_algebraMap_eq (fun _ ↦ rfl)
  let _ : Algebra k S := ((algebraMap D S).comp (algebraMap k D)).toAlgebra
  let _ : Algebra l T := ((algebraMap C T).comp (algebraMap l C)).toAlgebra
  have : IsScalarTower k D S := IsScalarTower.of_algebraMap_eq (fun _ ↦ rfl)
  have : IsScalarTower l C T := IsScalarTower.of_algebraMap_eq (fun _ ↦ rfl)
  let p := finiteExtensionRatFuncAlgebra k K D
  let q := finiteExtensionRatFuncAlgebra l L C
  let _ : Algebra (RatFunc k) D := p.val
  let _ : Algebra (RatFunc l) C := q.val
  have : IsScalarTower k (RatFunc k) D := p.property.1
  have : IsScalarTower l (RatFunc l) C := q.property.1
  have : _root_.FunctionField k D := p.property.2
  have : _root_.FunctionField l C := q.property.2
  have : IsGalois D S := IsGalois.tower_top_of_isGalois K D S
  have : IsGalois C T := IsGalois.tower_top_of_isGalois L C T
  have haction (g : Gal(S/D)) (x : S) : f (g x) = m.openEquiv g (f x) :=
    (he (g.restrictScalars K) x).trans (m.openEquiv_apply g (f x)).symm
  have hab := FiniteGaloisIntermediateField.subset_adjoin K ({a, b} : Set S)
  let x : D := ⟨a, hab (Set.mem_insert _ _)⟩
  let y : D := ⟨b, hab (Set.mem_insert_of_mem _ (Set.mem_singleton _))⟩
  exact map_add_base k l m.openEquiv f haction hm x y

end Nyll.NeukirchUchida.Positive

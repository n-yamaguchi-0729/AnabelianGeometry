/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.GeometricKernel.SmoothCurve
public import Nyll.EtaleFundamentalGroups.GeometricFiber.ArithmeticClosurePath
public import Nyll.ProCGroups.Abelian.ArithmeticDerivedRepointing

/-! # Tamagawa's characterization at arbitrary geometric points -/

public section

universe u

open AlgebraicGeometry AlgebraicGeometry.FiniteEtale CategoryTheory
open CategoryTheory.PreGaloisCategory HilbertianFields ProCGroups.FiniteGeneration
open ProCGroups.Abelian.MixedAbelianProSigma

namespace AnabelianGeometry.Absolute

/-- The geometric kernel can be recognized at the given point even if
that point was not presented as the image of a geometric-fiber point. -/
theorem isGreatest_full_kernel (k A : Type u) [Field k] [Field A] [Algebra k A]
    [IsSepClosure k A] [Field.FG k] [CharZero k]
    {X : Scheme.{u}} [CompactSpace X] [QuasiSeparatedSpace X]
    (f : X ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 f] [GeometricallyConnected f]
    {Ω : Type u} [Field Ω] [IsSepClosed Ω] (x : Spec (.of Ω) ⟶ X) :
    IsGreatest (finitelyGeneratedClosedNormals _) (arithmeticFundamentalGroupHom k A f x).ker := by
  have : IsSepClosed A := IsSepClosure.sep_closed k
  have : ConnectedSpace X := GeometricallyConnected.connectedSpace_of_subsingleton f
  let a := Spec.algebraMap k A
  let U := Limits.pullback a f
  have : ConnectedSpace U :=
    GeometricallyConnected.connectedSpace_of_subsingleton (Limits.pullback.fst a f)
  let z := (U.algClosedPoint (Classical.arbitrary U)).hom
  let y := z ≫ Limits.pullback.snd a f
  let p := arithmeticFundamentalGroupHom k A f y
  let q := arithmeticFundamentalGroupHom k A f x
  have h := ArithmeticIsomorphisms.isGreatest_geometricImage_of_smoothCurve k A X f z
  obtain ⟨_, _, he⟩ := arithmetic_exactSequence_of_isSepClosure k A X f z
  have hp : TopologicallyFinitelyGenerated p.ker := by
    change TopologicallyFinitelyGenerated (arithmeticFundamentalGroupHom k A f y).ker
    rw [he]
    exact h.1.2.2
  obtain ⟨t, ht⟩ := exists_arithmetic_closure_path f y x (AlgEquiv.refl : Gal(A/k))
  have ht' (γ : π₁ᵉᵗ(y)) : q (continuousConjAut t γ) = p γ := by
    exact ht γ
  apply (isHilbertian_of_fg k).isGreatest_ker_of_sepClosure q
    (arithmeticFundamentalGroupHom_surjective k A f x)
  rw [← ker_map_of_repointing p q (ContinuousMulEquiv.refl _) (continuousConjAut t) ht']
  exact topologicallyFinitelyGenerated_of_continuousSurjective _
    (subgroupImage_surjective (continuousConjAut t).toContinuousMonoidHom p.ker) hp

/-- The two bases, chosen closures and geometric points can all differ.
No arithmetic comparison is part of the input. -/
theorem uniqueFullGalois (k A l B : Type u) [Field k] [Field l] [Field A] [Field B]
    [Algebra k A] [Algebra l B] [IsSepClosure k A] [IsSepClosure l B]
    [Field.FG k] [CharZero k] [Field.FG l] [CharZero l]
    {X Y : Scheme.{u}} [CompactSpace X] [QuasiSeparatedSpace X]
    [CompactSpace Y] [QuasiSeparatedSpace Y]
    (f : X ⟶ Spec (.of k)) (g : Y ⟶ Spec (.of l))
    [SmoothOfRelativeDimension 1 f] [SmoothOfRelativeDimension 1 g]
    [GeometricallyConnected f] [GeometricallyConnected g]
    {Ω Ω' : Type u} [Field Ω] [Field Ω'] [IsSepClosed Ω] [IsSepClosed Ω']
    (x : Spec (.of Ω) ⟶ X) (y : Spec (.of Ω') ⟶ Y)
    (e : π₁ᵉᵗ(x) ≃ₜ* π₁ᵉᵗ(y)) :
    ∃! φ : Gal(A/k) ≃ₜ* Gal(B/l), ∀ z,
      φ (arithmeticFundamentalGroupHom k A f x z) =
        arithmeticFundamentalGroupHom l B g y (e z) := by
  have : ConnectedSpace X := GeometricallyConnected.connectedSpace_of_subsingleton f
  have : ConnectedSpace Y := GeometricallyConnected.connectedSpace_of_subsingleton g
  exact existsUnique_equiv_of_isGreatest _ _
    (arithmeticFundamentalGroupHom_surjective k A f x)
    (arithmeticFundamentalGroupHom_surjective l B g y)
    (isGreatest_full_kernel k A f x) (isGreatest_full_kernel l B g y) e

end AnabelianGeometry.Absolute

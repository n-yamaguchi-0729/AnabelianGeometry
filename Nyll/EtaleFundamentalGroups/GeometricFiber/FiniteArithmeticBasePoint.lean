/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.EtaleFundamentalGroups.GeometricFiber.AbelianArithmetic
public import Nyll.EtaleFundamentalGroups.GeometricFiber.FieldSourceBasePointComparison

/-! # Finite-field arithmetic projection under base-point change -/

public section

universe u

open CategoryTheory CategoryTheory.PreGaloisCategory ProCGroups.Abelian

namespace AlgebraicGeometry.FiniteEtale

variable (k κ : Type u) [Field k] [Finite k] [Field κ] [Algebra k κ]
    [IsSepClosure k κ] [IsSepClosed κ]
    {X : Scheme.{u}} {Ω Ω' : Type u} [Field Ω] [IsSepClosed Ω] [Field Ω'] [IsSepClosed Ω']
    (f : X ⟶ Spec (.of k)) (x : Spec (.of Ω) ⟶ X) (y : Spec (.of Ω') ⟶ X)

/-- Every isomorphism of fibre functors preserves the arithmetic
projection over a finite field, because its target is abelian. -/
theorem arithmeticFundamentalGroupHom_fiberIso
    (s : fiber x ≅ fiber y) (a : π₁ᵉᵗ(x)) :
    arithmeticFundamentalGroupHom k κ f y (fundamentalGroupIsoOfFiberIso x y s a) =
      arithmeticFundamentalGroupHom k κ f x a := by
  rw [← abelianArithmetic_mk, ← abelianArithmetic_mk]
  let t := (nonempty_fiber_iso (y ≫ f) (ξ k κ)).some
  let u := (pullbackFiberIso f x).symm ≪≫
    (pullback f).isoWhiskerLeft s ≪≫ pullbackFiberIso f y
  apply congrArg (finiteFieldAbelianEquiv k κ).symm
  change abelianFundamentalGroupHom y f (ξ k κ) (TopologicalAbelianization.mk _ (s.conjAut a)) =
    abelianFundamentalGroupHom x f (ξ k κ) (TopologicalAbelianization.mk _ a)
  rw [abelianFundamentalGroupHom_mk y f _ t, ← fundamentalGroupHom_conjAut,
    abelianFundamentalGroupHom_mk x f _ (u ≪≫ t), Iso.trans_conjAut u t]

end AlgebraicGeometry.FiniteEtale

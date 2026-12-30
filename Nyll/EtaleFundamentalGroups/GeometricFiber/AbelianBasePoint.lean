/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.EtaleFundamentalGroups.GeometricFiber.BasePoint
public import Nyll.ProCGroups.Abelian.TopologicalAbelianization

/-! # Canonical change of base point on abelianized étale fundamental groups -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.PreGaloisCategory ProCGroups.Abelian TopologicalSpace

namespace AlgebraicGeometry.FiniteEtale

variable {X Y : Scheme.{u}} [ConnectedSpace X] [ConnectedSpace Y]
    {Ω Ω' : Type u} [Field Ω] [Field Ω'] [IsSepClosed Ω] [IsSepClosed Ω']
    (x : Spec (.of Ω) ⟶ X) (x' : Spec (.of Ω') ⟶ X)

local notation "Ab" => TopologicalAbelianization.mk

omit [ConnectedSpace X] [IsSepClosed Ω] [IsSepClosed Ω'] in
/-- A different path between the same geometric points gives identical classes. -/
theorem abelian_conjAut_eq (t s : fiber x ≅ fiber x') (a : π₁ᵉᵗ(x)) :
    Ab π₁ᵉᵗ(x') (t.conjAut a) = Ab π₁ᵉᵗ(x') (s.conjAut a) := by
  change Ab π₁ᵉᵗ(x') (fundamentalGroupIsoOfFiberIso x x' t a) =
    Ab π₁ᵉᵗ(x') (fundamentalGroupIsoOfFiberIso x x' s a)
  rw [fundamentalGroupIsoOfFiberIso_eq_conj x x' s t, MulAut.conj_apply, map_mul,
    map_mul, map_inv, mul_comm _ (Ab _ (fundamentalGroupIsoOfFiberIso x x' s a)),
    mul_assoc, mul_inv_cancel, mul_one]

/-- Canonical change of base point on topological abelianizations. -/
def abelianBasePoint :
    TopologicalAbelianization π₁ᵉᵗ(x) ≃ₜ* TopologicalAbelianization π₁ᵉᵗ(x') :=
  TopologicalAbelianization.congr (fundamentalGroupIsoOfFiberIso x x'
    (nonempty_fiber_iso x x').some)

/-- Compute base-point change using any isomorphism of fibre functors. -/
theorem abelianBasePoint_mk (t : fiber x ≅ fiber x') (a : π₁ᵉᵗ(x)) :
    abelianBasePoint x x' (Ab π₁ᵉᵗ(x) a) = Ab π₁ᵉᵗ(x') (t.conjAut a) := by
  rw [abelianBasePoint, TopologicalAbelianization.congr_apply_mk]
  exact abelian_conjAut_eq x x' (nonempty_fiber_iso x x').some t a

/-- Functoriality of abelianized fundamental groups without a path as input. -/
def abelianFundamentalGroupHom (f : X ⟶ Y) (y : Spec (.of Ω') ⟶ Y) :
    TopologicalAbelianization π₁ᵉᵗ(x) →ₜ* TopologicalAbelianization π₁ᵉᵗ(y) :=
  (ContinuousMonoidHom.ofClass (abelianBasePoint (x ≫ f) y)).comp
    (TopologicalAbelianization.map (fundamentalGroupHom f x))

omit [ConnectedSpace X] in
/-- Compute the induced homomorphism with a specified path. -/
theorem abelianFundamentalGroupHom_mk (f : X ⟶ Y) (y : Spec (.of Ω') ⟶ Y)
    (t : fiber (x ≫ f) ≅ fiber y) (a : π₁ᵉᵗ(x)) :
    abelianFundamentalGroupHom x f y (Ab π₁ᵉᵗ(x) a) =
      Ab π₁ᵉᵗ(y) (t.conjAut (fundamentalGroupHom f x a)) := by
  change abelianBasePoint (x ≫ f) y (TopologicalAbelianization.map (fundamentalGroupHom f x)
    (Ab π₁ᵉᵗ(x) a)) = _
  rw [TopologicalAbelianization.map_apply_mk]
  exact abelianBasePoint_mk _ _ t _

end AlgebraicGeometry.FiniteEtale

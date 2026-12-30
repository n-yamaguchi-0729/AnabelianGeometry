/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.AffineChartPullbackInjective
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.ResiduePoleLinearIndependence

/-! # Recovery of chart independence from the original residue morphism -/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory IsLocalRing
open AlgebraicGeometry.Scheme.TwoAffineOpenCover

namespace AnabelianGeometry.WeightFiltration

/-- For a flat affine chart over a discrete valuation ring, independence
of the actual pullbacks to the chosen residue chart implies independence
over the valuation ring. -/
theorem affineChartPullback_linearIndependent_of_residue
    {A k J : Type} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [Field k] [Finite J] (e : ResidueField A ≃+* k)
    {X Y : Scheme} (c : X ⟶ Spec (.of A)) (d : Y ⟶ Spec (.of k))
    [Flat c] [LocallyOfFiniteType c]
    (φ : Y ⟶ X) (hφ : φ ≫ c =
      d ≫ Spec.map (CommRingCat.ofHom (e.toRingHom.comp (residue A))))
    (U : X.Opens) (V : Y.Opens) (hU : IsAffineOpen U) (hV : V ≤ φ ⁻¹ᵁ U)
    (v : J → Γ(X, U)) :
    let _ : Algebra A Γ(X, U) := algebraOfHom c U
    let _ : Algebra k Γ(Y, V) := algebraOfHom d V
    LinearIndependent k (fun i => φ.appLE U V hV (v i)) → LinearIndependent A v := by
  intro algA algk hl
  let ρ := e.toRingHom.comp (residue A)
  let : Algebra A k := ρ.toAlgebra
  let p := (φ.appLE U V hV).hom
  let f : Γ(X, U) →ₛₗ[ρ] Γ(Y, V) := {
    toFun := p
    map_add' := map_add p
    map_smul' := fun a x => by
      change p (a • x) = ρ a • p x
      rw [Algebra.smul_def, map_mul, Algebra.smul_def]
      exact congrArg (· * p x) (affineChartPullback_scalar c d φ hφ U V hV a) }
  let : Module.Flat A Γ(X, U) := (affineChartSections_flat_finiteType c U hU).1
  exact linearIndependent_of_flatDVRResidue e f v hl

end AnabelianGeometry.WeightFiltration

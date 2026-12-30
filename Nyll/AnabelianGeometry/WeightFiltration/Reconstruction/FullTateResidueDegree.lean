/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.FullTateResiduePoints
public import Nyll.SchemeTheory.Morphisms.FiniteFieldFixedPoints
public import Nyll.ProCGroups.Abelian.FullTateFixedCoinvariants

/-!
# Actions fixing a finite residue extension

An action on the geometric residue field which fixes the specified
degree-n field fixes every point in the kernel of Fⁿ − 1. Applying this
pointwise result to integral Tate modules avoids a choice of generators
on the p-primary part.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory GoodReductionJacobian
open GoodReductionJacobian.RelativeGroupLaw ProCGroups.FullTateModule

namespace AnabelianGeometry.WeightFiltration

universe u

variable {R : Type u} [CommRing R] (k Ω : Type u) [Field k] [Fintype k] [Field Ω]
variable [Algebra R k] [Algebra k Ω] [Algebra R Ω] [IsScalarTower R k Ω]
variable [Algebra.IsAlgebraic k Ω]
variable {J : Scheme.{u}} {f : J ⟶ Spec (CommRingCat.of R)}
variable (G : RelativeGroupLaw R f) (hc : G.IsCommutative)
variable (n : ℕ) (τ : Ω →ₐ[R] Ω)

local notation "σ" => FiniteField.frobeniusAlgEquivOfAlgebraic k Ω
local notation "D" => frobeniusDifference (residuePointFrobenius k Ω G hc) n

/-- Coefficient actions commute with the arithmetic Frobenius displacement. -/
theorem residuePointDifference_commutes (x : G.AlgPoints hc Ω) :
    D (AlgPoints.map τ x) = AlgPoints.map τ (D x) := by
  let a := ((σ ^ n).restrictScalars R).toAlgHom
  have h : a.comp τ = τ.comp a := by
    apply AlgHom.ext
    intro z
    change (σ ^ n) (τ z) = τ ((σ ^ n) z)
    rw [AlgEquiv.coe_pow, FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate, map_pow]
  unfold frobeniusDifference
  rw [residuePointFrobenius_pow]
  change AlgPoints.map a (AlgPoints.map τ x) - AlgPoints.map τ x =
    AlgPoints.map τ (AlgPoints.map a x - x)
  rw [map_sub, ← AddMonoidHom.comp_apply, ← AlgPoints.map_comp, h,
    AlgPoints.map_comp, AddMonoidHom.comp_apply]

/-- A coefficient action fixing the chosen degree-n finite field fixes every
point whose arithmetic Frobenius displacement of degree n vanishes. -/
theorem residuePointDifference_fixed (E : Type u) [Field E] [Finite E]
    [Algebra k E] [Algebra E Ω] [IsScalarTower k E Ω] (hn : Module.finrank k E = n)
    (hτ : ∀ z : E, τ (algebraMap E Ω z) = algebraMap E Ω z)
    (x : G.AlgPoints hc Ω) (hx : D x = 0) : AlgPoints.map τ x = x := by
  unfold frobeniusDifference at hx
  rw [residuePointFrobenius_pow] at hx
  have he : AlgPoints.map ((σ ^ n).restrictScalars R).toAlgHom x = x := sub_eq_zero.mp hx
  have hp := congrArg (fun z : G.AlgPoints hc Ω => (AlgPoints.toPoint z).val) he
  obtain ⟨q, hq⟩ := exists_schemeHom_of_frobenius_pow_fixed k E Ω n hn J
    (AlgPoints.toPoint x).val hp
  have hj : CommRingCat.ofHom (algebraMap E Ω) ≫ CommRingCat.ofHom τ.toRingHom =
      CommRingCat.ofHom (algebraMap E Ω) :=
    CommRingCat.hom_ext (RingHom.ext hτ)
  apply AlgPoints.toPoint_injective
  apply Subtype.ext
  rw [AlgPoints.toPoint_map_coe, ← hq, ← Category.assoc, ← Spec.map_comp, hj]

end AnabelianGeometry.WeightFiltration

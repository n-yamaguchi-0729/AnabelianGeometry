/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ModuliOfCurves.Belyi.Action
public import Nyll.ModuliOfCurves.Belyi.Detect
public import Nyll.ModuliOfCurves.Belyi.Exact
public import Nyll.ModuliOfCurves.Belyi.Criterion

/-!
# Faithfulness of the Belyi representation

An element centralizing the geometric kernel and the loop at 2 with the
same arithmetic label differ by a geometric loop. Thus the corresponding
coefficient map acts by an inner automorphism. The polynomial covers then
force it to be the identity.
-/

@[expose] public noncomputable section

namespace Nyll.ModuliOfCurves.Belyi

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale

universe u

variable (k L : Type u) [Field k] [Field L] [Algebra k L] [IsSepClosure k L]
  [IsAlgClosed L] [CharZero L] [Algebra.IsAlgebraic ℚ L]

local notation "p" => projection (algebraMap k L)
local notation "z" => atTwo L ≫ p
local notation "π" => arithmeticFundamentalGroupHom k L (structureMap k) z

/-- A Galois element admitting a lift that centralizes the geometric
subgroup fixes every element of the coefficient field. -/
theorem eq_one_of_centralizing_lift (σ : L ≃ₐ[k] L) (c : Aut (fiber z))
    (hc : c ∈ Subgroup.centralizer ((π).toMonoidHom.ker : Set _))
    (he : (π) (loop σ) = (π) c) : σ = 1 := by
  have : ConnectedSpace (Spec (.of (Base L))) := line_connected L
  have hj := exact_of_pullback (structureMap k) p (structureMap L)
    (base_pullback (algebraMap k L)) (atTwo L)
  have hi := inner_of_centralizer (π).toMonoidHom
    (fundamentalGroupHom p (atTwo L)).toMonoidHom hj.2 c (loop σ) hc he
  have h := natural_lifts_of_deck p (projection σ.toRingHom) (projection_over σ)
    (atTwo L) (source σ) (source_atTwo σ) hj.1 hi
  exact AlgEquiv.ext (fixed_of_natural_scheme_lifts σ.toRingHom h)

/-- The geometric kernel of the punctured line is self-centralizing. -/
theorem centralizer_atTwo :
    Subgroup.centralizer ((π).toMonoidHom.ker : Set _) ≤ (π).toMonoidHom.ker := by
  obtain ⟨α, hα⟩ := loop_labels (k := k) (L := L)
  intro c hc
  let σ := α⁻¹ * (π) c * α
  have he : (π) (loop σ) = (π) c := by
    rw [hα]
    unfold σ
    rw [← mul_assoc, mul_inv_cancel_left, mul_inv_cancel_right]
  have hs := eq_one_of_centralizing_lift k L σ c hc he
  change (π) c = 1
  rw [← he, hα, hs, mul_one, mul_inv_cancel]

/-- Belyi's injectivity theorem for an algebraic extension of ℚ. The group
is the full geometric étale fundamental group of the three-punctured line.
The chosen geometric point and its separably closed source are arbitrary. -/
theorem geometricOuterAction_injective {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    (x : Spec (.of Ω) ⟶ Limits.pullback (Spec.map (CommRingCat.ofHom (algebraMap k L)))
      (structureMap k)) :
    letI := geometric_connected (algebraMap k L)
    Function.Injective (Monodromy.geometricOuterAction k L _ (structureMap k) x) := by
  let := geometric_connected (algebraMap k L)
  exact injective_of_centralizer (structureMap k) z (centralizer_atTwo k L) x

end Nyll.ModuliOfCurves.Belyi

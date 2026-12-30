/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.RingTheory.Localization.Defs
public import Mathlib.Algebra.GroupWithZero.NonZeroDivisors
public import Nyll.AlgebraicCurves.RelativeDivisors.Cartier.Cartier
import Nyll.AlgebraicCurves.RelativeDivisors.Cartier.EffectiveCartierInvertibility
import Nyll.SchemeTheory.Sheaves.IdealSheafComap
import StacksFrontier.AlgebraicGeometry.Divisors.RegularFlatRingMap

/-!
# Scheme Ideal Sheaf Data Is Invertible comap of is Open Immersion
-/

@[expose] public section

section ProofImplementation

namespace AlgebraicCurves.Geometry.Sheaves.Proofs
namespace Scheme_IdealSheafData_IsInvertible_comap_of_isOpenImmersion

universe u

open CategoryTheory AlgebraicGeometry

theorem _root_.AlgebraicGeometry.Scheme.IdealSheafData.IsInvertible.comap_of_isOpenImmersion
    {X Y : Scheme.{u}} {I : X.IdealSheafData} (hI : I.IsInvertible) (j : Y ⟶ X) [IsOpenImmersion j]
      :
    (I.comap j).IsInvertible := by
  apply Scheme.IdealSheafData.IsEffectiveCartier.isInvertible
  intro y
  obtain ⟨U, hyU, g, hg, hIg⟩ := hI.isEffectiveCartier (j y)
  obtain ⟨_, ⟨V, hV, rfl⟩, hyV, hle⟩ := Y.isBasis_affineOpens.exists_subset_of_mem_open
    (show y ∈ j ⁻¹ᵁ U.val from hyU) (j ⁻¹ᵁ U.val).isOpen
  let Vaff : Y.affineOpens := ⟨V, hV⟩
  let φ := (j.appLE U V hle).hom
  refine ⟨Vaff, hyV, φ g, isRegular_map_of_flat φ (j.flat_appLE U.property hV hle) hg, ?_⟩
  rw [Stacks.IdealSheaf.ideal_comap_appLE I j U Vaff hle,
    hIg, Ideal.map_span, Set.image_singleton]
end Scheme_IdealSheafData_IsInvertible_comap_of_isOpenImmersion
end AlgebraicCurves.Geometry.Sheaves.Proofs
end ProofImplementation

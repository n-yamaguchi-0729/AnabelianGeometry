/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
public import Nyll.AlgebraicCurves.Cohomology.Sheaves.EulerCharacteristic.InvertibleIdealEulerCharSectionsOfTensorInvModuleEq
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.InvertibleIdealMulInvModuleIsoTensor
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.InvertibleIdealInvertibleInvModule

/-! # Finiteness of products and the change in Euler number -/

@[expose] public section

universe u

open CategoryTheory MonoidalCategory

namespace AlgebraicGeometry.Scheme.IdealSheafData

theorem finite_product_over {X S : Scheme.{u}} (f : X ⟶ S) [IsProper f]
    (I J : X.IdealSheafData) [IsFinite (I.subschemeι ≫ f)] [IsFinite (J.subschemeι ≫ f)] :
    IsFinite ((I * J).subschemeι ≫ f) := by
  suffices LocallyQuasiFinite ((I * J).subschemeι ≫ f) from
    IsFinite.of_isProper_of_locallyQuasiFinite _
  apply LocallyQuasiFinite.of_finite_preimage_singleton
  intro y
  have piece (D : X.IdealSheafData) [IsFinite (D.subschemeι ≫ f)] :
      ((D.support : Set X) ∩ f ⁻¹' {y}).Finite := by
    rw [← D.range_subschemeι]
    refine (((D.subschemeι ≫ f).finite_preimage_singleton y).image D.subschemeι).subset ?_
    rintro _ ⟨⟨z, rfl⟩, hz⟩
    exact ⟨z, hz, rfl⟩
  have both := (piece I).union (piece J)
  rw [← Set.union_inter_distrib_right, ← TopologicalSpace.Closeds.coe_sup,
    ← support_mul, ← range_subschemeι] at both
  have pre := both.preimage (I * J).subschemeι.isClosedEmbedding.injective.injOn
  exact pre.subset fun z hz => ⟨Set.mem_range_self z, hz⟩

namespace IsInvertible

theorem twist_change {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))
    [IsProper f] (C : X.TwoAffineOpenCover) {I : X.IdealSheafData}
    (h : I.IsInvertible) [IsFinite (I.subschemeι ≫ f)] (y : Spec (.of k))
    {L : X.Modules} (line : Modules.IsInvertible L) :
    C.eulerNumber f (L ⊗ I.invModule) =
      C.eulerNumber f L + (I.subschemeι ≫ f).finrank y := by
  refine eulerChar_sectionsOf_tensor_invModule_eq f h inferInstance ?_ L line C
  intro t
  rw [Subsingleton.elim (α := PrimeSpectrum k) t y]

theorem isFinite_and_finrank_mul_subscheme_comp_eq_add
    {κ : Type u} [Field κ] {X : Scheme.{u}} (f : X ⟶ Spec (.of κ)) [IsProper f]
    (𝒱 : X.TwoAffineOpenCover) {I J : X.IdealSheafData} (hI : I.IsInvertible)
    (hJ : J.IsInvertible) [IsFinite (I.subschemeι ≫ f)] [IsFinite (J.subschemeι ≫ f)]
    (y : Spec (.of κ)) :
    IsFinite ((I * J).subschemeι ≫ f) ∧
      ((I * J).subschemeι ≫ f).finrank y =
        (I.subschemeι ≫ f).finrank y + (J.subschemeι ≫ f).finrank y := by
  have finite := finite_product_over f I J
  refine ⟨finite, ?_⟩
  obtain ⟨comparison⟩ := nonempty_mul_invModule_iso_tensor hI hJ
  let L := 𝟙_ X.Modules
  have line : Modules.IsInvertible L := Modules.IsInvertible.unit _
  have twice := 𝒱.eulerNumber_iso f
    (whiskerLeftIso L comparison ≪≫ (α_ L I.invModule J.invModule).symm)
  rw [twist_change f 𝒱 (hI.mul hJ) y line,
    twist_change f 𝒱 hJ y (line.tensor hI.isInvertible_invModule),
    twist_change f 𝒱 hI y line, add_assoc] at twice
  exact_mod_cast add_left_cancel twice

end IsInvertible

end AlgebraicGeometry.Scheme.IdealSheafData

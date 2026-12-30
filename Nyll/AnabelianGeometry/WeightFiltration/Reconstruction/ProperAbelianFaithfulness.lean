/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.AbelianActionCohomology
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.AllGenusAbelianIsoUniqueness
public import Nyll.JacobianVarieties.Kummer.ProperCurveH1Faithfulness
public import Mathlib.Data.Nat.Prime.Infinite

/-!
# Abelian faithfulness in genus at least two in every characteristic

Choose a prime invertible in the ground field. Trivial geometric abelian
action implies trivial pullback on rational H¹, which detects the identity
on the proper curve by Lefschetz. A nonempty open surjects on fundamental
groups, so the result applies to every open of that curve.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.PreGaloisCategory AlgebraicGeometry
open AlgebraicGeometry.FiniteEtale AlgebraicCurve ProCGroups.Abelian

namespace AnabelianGeometry.WeightFiltration

section Endomorphisms

universe u

variable {K F : Type u} [Field K] [IsAlgClosed K] [Field F] [Algebra K F]
  [IsCurveOver K F] (M : CurveModel K F)

/-- In genus at least two the full abelian action detects the identity
endomorphism, without any marked point or boundary condition. -/
theorem properCurveEndomorphism_eq_id_of_fullAbelianAction_eq_id
    (hg : 2 ≤ genusFF K F) (v : M.C ⟶ M.C) (hv : v ≫ M.toBase = M.toBase)
    {Ω : Type u} [Field Ω] [IsSepClosed Ω] (x : Spec (.of Ω) ⟶ M.C)
    (t : fiber (x ≫ v) ≅ fiber x)
    (hAb : TopologicalAbelianization.map
        ((ContinuousMonoidHom.ofClass (continuousConjAut t)).comp
          (fundamentalGroupHom v x)) =
      ContinuousMonoidHom.id (TopologicalAbelianization π₁ᵉᵗ(x))) :
    v = 𝟙 M.C := by
  obtain ⟨ℓ, hbound, hprime⟩ := Nat.exists_infinite_primes (ringChar K + 1)
  have : Fact ℓ.Prime := ⟨hprime⟩
  have hunit : IsUnit (ℓ : K) := isUnit_iff_ne_zero.mpr
    (CharP.cast_ne_zero_of_ne_of_prime K hprime
      (ne_of_lt (lt_of_lt_of_le (Nat.lt_succ_self _) hbound)))
  exact M.endomorphism_eq_id_of_rationalH1Pullback_eq_one ℓ hunit hg v hv
    (rationalH1Pullback_eq_one_of_fullAbelianAction_eq_id v x t hAb ℓ)

/-- Abelian faithfulness for any nonempty open in a genus-at-least-two curve,
at an arbitrary geometric base point of the open. -/
theorem openCurveIso_eq_refl_of_two_le_genus_of_fullAbelianAction_eq_id
    (hg : 2 ≤ genusFF K F)
    {U : Scheme.{u}} (j : U ⟶ M.C) [IsOpenImmersion j]
    {Ω : Type u} [Field Ω] [IsSepClosed Ω] (x : Spec (.of Ω) ⟶ U)
    (I : U ≅ U) (hI : I.hom ≫ j ≫ M.toBase = j ≫ M.toBase)
    (t : fiber (x ≫ I.hom) ≅ fiber x)
    (hAb : TopologicalAbelianization.map
        ((ContinuousMonoidHom.ofClass (continuousConjAut t)).comp
          (fundamentalGroupHom I.hom x)) =
      ContinuousMonoidHom.id (TopologicalAbelianization π₁ᵉᵗ(x))) :
    I = Iso.refl U := by
  have : Nonempty U := ⟨x (IsLocalRing.closedPoint Ω)⟩
  have : Smooth M.toBase := SmoothOfRelativeDimension.smooth 1 M.toBase
  have : IsNormalIntegral M.C := IsNormalIntegral.of_stalks M.C
    (fun z => (Smooth.isDomain_and_isIntegrallyClosed_stalk_of_field M.toBase z).2)
  have : IsLocallyNoetherian M.C := LocallyOfFiniteType.isLocallyNoetherian M.toBase
  have hsem : I.hom ≫ (j ≫ M.toBase) ≫
      Spec.map (CommRingCat.ofHom (RingEquiv.refl K).toRingHom) = j ≫ M.toBase := by
    simpa only [RingEquiv.toRingHom_refl', CommRingCat.ofHom_id, Spec.map_id,
      Category.comp_id] using hI
  obtain ⟨C, hComm, hC⟩ :=
    Scheme.exists_semilinear_compactificationIso M.toBase M.toBase j j I (RingEquiv.refl K) hsem
  have hLinear : C.hom ≫ M.toBase = M.toBase := by
    simpa only [RingEquiv.toRingHom_refl', CommRingCat.ofHom_id, Spec.map_id,
      Category.comp_id] using hC
  obtain ⟨s, hs⟩ := exists_fullAbelianAction_eq_id_of_surjective_square
    I.hom j C.hom hComm.symm x (fundamentalGroupHom_surjective_of_isOpenImmersion j x) t hAb
  have hId := properCurveEndomorphism_eq_id_of_fullAbelianAction_eq_id
    M hg C.hom hLinear (x ≫ j) s hs
  apply Iso.ext
  apply (cancel_mono j).mp
  change I.hom ≫ j = (𝟙 U) ≫ j
  rw [← hComm, hId, Category.comp_id, Category.id_comp]

end Endomorphisms

/-- In arbitrary characteristic, when the compactification has genus at least
two, the full geometric abelian action distinguishes all linear isomorphisms
of the given open to any target. -/
theorem openCurveIso_eq_of_fullAbelianAction_eq_of_two_le_genus
    {K F : Type} [Field K] [IsAlgClosed K] [Field F] [Algebra K F]
    [IsCurveOver K F] (M : CurveModel K F) (hg : 2 ≤ genusFF K F)
    {U : Scheme} (j : U ⟶ M.C) [IsOpenImmersion j]
    {Ω : Type} [Field Ω] [IsSepClosed Ω] (x : Spec (.of Ω) ⟶ U)
    {V : Scheme} (g : V ⟶ Spec (.of K)) {Λ : Type} [Field Λ] [IsSepClosed Λ]
    (y : Spec (.of Λ) ⟶ V)
    (α β : U ≅ V) (hα : α.hom ≫ g = j ≫ M.toBase)
    (hβ : β.hom ≫ g = j ≫ M.toBase)
    (tα : fiber (x ≫ α.hom) ≅ fiber y) (tβ : fiber (x ≫ β.hom) ≅ fiber y)
    (heq : TopologicalAbelianization.map
        ((ContinuousMonoidHom.ofClass (continuousConjAut tα)).comp
          (fundamentalGroupHom α.hom x)) =
      TopologicalAbelianization.map
        ((ContinuousMonoidHom.ofClass (continuousConjAut tβ)).comp
          (fundamentalGroupHom β.hom x))) :
    α = β := by
  have : Nonempty U := ⟨x (IsLocalRing.closedPoint Ω)⟩
  have : IsIntegral U := isIntegral_of_isOpenImmersion j
  exact openCurveIso_eq_of_automorphism_faithful (j ≫ M.toBase) x
    (openCurveIso_eq_refl_of_two_le_genus_of_fullAbelianAction_eq_id M hg j x)
    g y α β hα hβ tα tβ heq

end AnabelianGeometry.WeightFiltration

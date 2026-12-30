/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JacobianVarieties.Albanese.SameDivisorDescent
public import Nyll.JacobianVarieties.Albanese.FiniteSums
public import Nyll.AlgebraicCurves.RelativeDivisors.LineBundles.LinearPencilDivisor
public import Nyll.AlgebraicCurves.RelativeDivisors.LineBundles.LinearPencilSections
public import Nyll.AlgebraicCurves.RelativeDivisors.Representability.RelEffCartierDivFunctor
public import Nyll.AlgebraicCurves.RelativeDivisors.Cartier.RelEffCartierDiv
public import Nyll.AlgebraicCurves.RelativeDivisors.Representability.IsUniversal
public import Nyll.AlgebraicCurves.Models.Charts.IsAffineOpenMemFinsetField
public import Nyll.AlgebraicCurves.Geometry.AbelianSchemes.AffineLineConstancy
public import Nyll.AbelianVarieties.Basic
public import Nyll.SchemeTheory.GroupSchemes.RelativeGroupLaw.Basic
public import Nyll.SchemeTheory.CategoryTheory.SchemeHomOver
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Pullback.UniqueSectionPullbackSectionClosedCover
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.InvertibleZeroSchemeIdealEq
public import StacksFrontier.AlgebraicGeometry.Variety.GeometricIrreducibleComponents.ConnectedComponents
public import Mathlib.AlgebraicGeometry.Geometrically.Integral
public import Mathlib.AlgebraicGeometry.Geometrically.Connected
public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

/-!+# Finite sums are constant along an actual linear pencil

The independent pencil supplies a relative divisor over the affine line. Its
actual classifying morphism into the universal divisor scheme, followed by the
descended finite sum, is constant. The parameter fibres retain the same degree
and their ideals are identified with the original linear combinations.
For nonzero dependent sections, the ground-field scalar is a unit and the
two actual zero-scheme ideals coincide.
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open AlgebraicGeometry AlgebraicGeometry.LinearPencil
open NeronModelInfra GoodReductionJacobian
open AlgebraicGeometry.Scheme.Modules (unitHomEquivTop)

namespace JacobianVarieties.Albanese

/-- The universal effective divisor in each degree over a field. -/
theorem universalDivisorOverField
    {K : Type u} [Field K] {C : Scheme.{u}}
    (c : C ⟶ Spec (CommRingCat.of K)) [IsProper c]
    [SmoothOfRelativeDimension 1 c] [GeometricallyIntegral c] (r : ℕ) :
    ∃ (Y : Scheme.{u}) (y : Y ⟶ Spec (CommRingCat.of K))
      (U : RelEffCartierDiv c r y), U.IsUniversal := by
  have : IsIntegral C := GeometricallyIntegral.isIntegral_of_subsingleton c
  apply RelEffCartierDiv.exists_isUniversal c ?_ r
  intro V F hF
  by_cases hV : (V : (Spec (CommRingCat.of K)).Opens) = ⊥
  · refine ⟨⊥, isAffineOpen_bot C, bot_le, ?_⟩
    intro x hx
    have h := hF x hx
    rw [hV] at h
    exact h
  · have hne : ((V : (Spec (CommRingCat.of K)).Opens) :
        Set (Spec (CommRingCat.of K))).Nonempty := by
      apply Set.ne_empty_iff_nonempty.mp
      intro h
      exact hV (SetLike.ext' h)
    obtain ⟨t, ht⟩ := hne
    have hVtop : (V : (Spec (CommRingCat.of K)).Opens) = ⊤ := by
      apply top_unique
      intro t' _
      exact (Subsingleton.elim t t') ▸ ht
    obtain ⟨W, hW, hFW⟩ := AlgebraicCurve.exists_isAffineOpen_forall_mem_of_finset_of_field c F
    refine ⟨W, hW, ?_, hFW⟩
    rw [hVtop]
    exact le_top

/-- The classifying map of a divisor commutes with pullback. -/
theorem universalLiftPullback
    {C S Y T T' : Scheme.{u}} {c : C ⟶ S} {r : ℕ}
    {y : Y ⟶ S} {U : RelEffCartierDiv c r y} (hU : U.IsUniversal)
    {g : T ⟶ S} (D : RelEffCartierDiv c r g)
    {g' : T' ⟶ S} (φ : T' ⟶ T) (hφ : φ ≫ g = g') :
    hU.lift (D.pullbackAlong φ hφ) = φ ≫ hU.lift D := by
  symm
  apply hU.eq_lift (by rw [Category.assoc, hU.lift_comp, hφ])
  have h : U.pullbackAlong (φ ≫ hU.lift D)
      (by rw [Category.assoc, hU.lift_comp, hφ]) = D.pullbackAlong φ hφ := by
    rw [← U.pullbackAlong_comp (hU.lift D) (hU.lift_comp D) φ hφ,
      hU.pullbackAlong_lift]
  exact congrArg RelEffCartierDiv.I h

/-- The ideal of a parameter fibre, transported from `C × Spec K` back to `C`.
The fibre divisor has exactly the degree of the pencil. -/
theorem pencilDivisor_fibre_ideal
    {K : Type u} [Field K] {C : Scheme.{u}}
    (c : C ⟶ Spec (CommRingCat.of K)) (M : C.Modules)
    (hM : Scheme.Modules.IsInvertible M) (v : Fin 2 → Γ(M, ⊤))
    {r : ℕ} (P : RelEffCartierDiv c r lineMap)
    (hP : P.I = Scheme.Modules.zeroSchemeIdeal (pencilMorphism c M v)) (a : K) :
    (P.pullbackAlong (evaluate a) (evaluate_comp_lineMap a)).I.comap
        (inv (pullback.fst c (𝟙 (Spec (CommRingCat.of K))))) =
      Scheme.Modules.zeroSchemeIdeal (unitHomEquivTop M
        ((1 - c.appTop ((Scheme.ΓSpecIso (CommRingCat.of K)).inv a)) • v 0 +
          c.appTop ((Scheme.ΓSpecIso (CommRingCat.of K)).inv a) • v 1)) := by
  have hmap : inv (pullback.fst c (𝟙 (Spec (CommRingCat.of K)))) ≫
      mapOnProdOver c (evaluate a) (evaluate_comp_lineMap a) = fibre c a := by
    apply pullback.hom_ext
    · rw [Category.assoc, mapOnProdOver_fst, IsIso.inv_hom_id, fibre_fst]
    · rw [Category.assoc, mapOnProdOver_snd, fibre_snd]
      have hsnd : pullback.snd c (𝟙 (Spec (CommRingCat.of K))) =
          pullback.fst c (𝟙 _) ≫ c := by
        simpa only [Category.comp_id] using (pullback.condition (f := c) (g := 𝟙 _)).symm
      rw [hsnd, ← Category.assoc, ← Category.assoc, IsIso.inv_hom_id, Category.id_comp]
  change (P.I.comap _).comap _ = _
  erw [← Scheme.IdealSheafData.comap_comp, hmap, hP]
  exact zeroSchemeIdeal_pencilMorphism_fibre c M hM v a

/-- The two endpoint divisors have the original zero ideals, and both have
the degree `r` of the actual pencil divisor. -/
theorem pencilDivisor_endpoint_ideals
    {K : Type u} [Field K] {C : Scheme.{u}}
    (c : C ⟶ Spec (CommRingCat.of K)) (M : C.Modules)
    (hM : Scheme.Modules.IsInvertible M) (v : Fin 2 → Γ(M, ⊤))
    {r : ℕ} (P : RelEffCartierDiv c r lineMap)
    (hP : P.I = Scheme.Modules.zeroSchemeIdeal (pencilMorphism c M v)) :
    (P.pullbackAlong (evaluate (0 : K)) (evaluate_comp_lineMap 0)).I.comap
        (inv (pullback.fst c (𝟙 (Spec (CommRingCat.of K))))) =
      Scheme.Modules.zeroSchemeIdeal (unitHomEquivTop M (v 0)) ∧
    (P.pullbackAlong (evaluate (1 : K)) (evaluate_comp_lineMap 1)).I.comap
        (inv (pullback.fst c (𝟙 (Spec (CommRingCat.of K))))) =
      Scheme.Modules.zeroSchemeIdeal (unitHomEquivTop M (v 1)) := by
  constructor
  · rw [pencilDivisor_fibre_ideal c M hM v P hP, map_zero, map_zero, sub_zero,
      one_smul, zero_smul, add_zero]
  · rw [pencilDivisor_fibre_ideal c M hM v P hP, map_one, map_one, sub_self,
      zero_smul, one_smul, zero_add]

/-- Two nonzero dependent sections of the same invertible module differ by a
unit from the ground field, so their actual zero-scheme ideals coincide. -/
theorem zeroSchemeIdeal_eq_of_dependent_sections
    {K : Type u} [Field K] {C : Scheme.{u}}
    (c : C ⟶ Spec (CommRingCat.of K)) (M : C.Modules)
    (hM : Scheme.Modules.IsInvertible M) :
    let : Algebra K Γ(C, ⊤) :=
      ((Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ c.appTop).hom.toAlgebra
    let : Module K Γ(M, ⊤) := Module.compHom _ (algebraMap K Γ(C, ⊤))
    ∀ (v : Fin 2 → Γ(M, ⊤)), v 0 ≠ 0 → v 1 ≠ 0 →
      ¬ LinearIndependent K v →
      Scheme.Modules.zeroSchemeIdeal (unitHomEquivTop M (v 0)) =
        Scheme.Modules.zeroSchemeIdeal (unitHomEquivTop M (v 1)) := by
  intro algK modK v h0 h1 hv
  classical
  have hn : ¬ ∀ a : K, a • v 1 ≠ v 0 := by
    intro h
    exact hv (linearIndependent_fin2.mpr ⟨h1, h⟩)
  obtain ⟨a, ha⟩ := not_forall.mp hn
  have heq : a • v 1 = v 0 := not_not.mp ha
  have ha0 : a ≠ 0 := by
    intro hz
    rw [hz, zero_smul] at heq
    exact h0 heq.symm
  have hu : IsUnit (algebraMap K Γ(C, ⊤) a) :=
    (isUnit_iff_ne_zero.mpr ha0).map (algebraMap K Γ(C, ⊤))
  symm
  apply hM.zeroSchemeIdeal_eq_of_app_eq_smul
    (unitHomEquivTop M (v 1)) (unitHomEquivTop M (v 0))
    (algebraMap K Γ(C, ⊤) a) hu
  change (unitHomEquivTop M).symm (unitHomEquivTop M (v 0)) =
    algebraMap K Γ(C, ⊤) a • (unitHomEquivTop M).symm (unitHomEquivTop M (v 1))
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  exact heq.symm

/-- An independent pencil has an actual universal classifying map and a descended
finite sum whose values on all parameter fibres are equal. No divisor
representability or linear-equivalence invariance is assumed. -/
theorem exists_pencilSum
    {K : Type u} [Field K] {C B : Scheme.{u}}
    (c : C ⟶ Spec (CommRingCat.of K)) [IsProper c]
    [SmoothOfRelativeDimension 1 c] [GeometricallyIntegral c]
    (s : Spec (CommRingCat.of K) ⟶ C) (hs : s ≫ c = 𝟙 _)
    {b : B ⟶ Spec (CommRingCat.of K)} [Smooth b] [IsProper b]
    [GeometricallyIntegral b] (G : RelativeGroupLaw K b) (q : SchemeHomOver c b)
    (M : C.Modules) (hM : Scheme.Modules.IsInvertible M) :
    let : Algebra K Γ(C, ⊤) :=
      ((Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ c.appTop).hom.toAlgebra
    let : Module K Γ(M, ⊤) := Module.compHom _ (algebraMap K Γ(C, ⊤))
    ∀ (v : Fin 2 → Γ(M, ⊤)), LinearIndependent K v →
      ∃ (r : ℕ) (P : RelEffCartierDiv c r lineMap)
        (Y : Scheme.{u}) (y : Y ⟶ Spec (CommRingCat.of K))
        (U : RelEffCartierDiv c r y) (hU : U.IsUniversal)
        (σ : finFibrePow c r ⟶ Y) (hσ : σ ≫ y = finFibrePow.toBase c r)
        (sum : SchemeHomOver y b),
        P.I = Scheme.Modules.zeroSchemeIdeal (pencilMorphism c M v) ∧
        U.I.comap (mapOnProdOver c σ hσ) = fibrePowOver.tautIdeal c r ∧
        σ ≫ sum.val = (G.finiteSumMap c q r).val ∧
        (∀ (a a' : K),
          hU.lift (P.pullbackAlong (evaluate a) (evaluate_comp_lineMap a)) ≫ sum.val =
          hU.lift (P.pullbackAlong (evaluate a') (evaluate_comp_lineMap a')) ≫ sum.val) := by
  intro algK modK v hv
  have : GeometricallyConnected c := GeometricallyIrreducible.geometricallyConnected c
  have : GeometricallyConnected b := GeometricallyIrreducible.geometricallyConnected b
  obtain ⟨r, P, hP, -⟩ := exists_pencilDivisor c M hM v hv
  obtain ⟨Y, y, U, hU⟩ := universalDivisorOverField c r
  obtain ⟨σ, hσ, sum, hI, -, -, -, hsum, -⟩ :=
    exists_finiteSumMap_desc c s hs G q hU
  let hB : GoodReductionJacobian.AbelianSchemePropertyBundle K b :=
    ⟨⟨inferInstance, inferInstance, b.isConnected_preimage_singleton⟩, ⟨G⟩⟩
  have hbase : (hU.lift P ≫ sum.val) ≫ b =
      Spec.map (CommRingCat.ofHom (algebraMap K (Polynomial K))) := by
    rw [Category.assoc, sum.property, hU.lift_comp]
    rfl
  obtain ⟨a₀, -, hconst⟩ := GoodReductionJacobian.exists_eq_const_of_affineLine K hB
    (hU.lift P ≫ sum.val) hbase
  change hU.lift P ≫ sum.val = lineMap ≫ a₀ at hconst
  refine ⟨r, P, Y, y, U, hU, σ, hσ, sum, hP, hI, hsum, ?_⟩
  intro a a'
  rw [universalLiftPullback, universalLiftPullback, Category.assoc, Category.assoc,
    hconst, ← Category.assoc, ← Category.assoc, evaluate_comp_lineMap,
    evaluate_comp_lineMap]

end JacobianVarieties.Albanese

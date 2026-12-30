/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.FiniteMarkedProperCurveIsomorphisms
public import Nyll.JacobianVarieties.Kummer.PeriodicCurvePoint
public import Nyll.SchemeTheory.Morphisms.GeometricallyIntegralAlgClosed

/-!
# Finite order of proper curve automorphisms

A periodic point puts a positive power in the finite stabilizer of a single
mark. No global choice of marks invariant under all automorphisms is needed.
-/

public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.SmoothProperCurve AlgebraicCurve
open NeronModelInfra

namespace AnabelianGeometry.WeightFiltration

universe u

private theorem automorphism_power_commutes
    {C D : Scheme.{u}} (f : C ⟶ D) (v : Aut C) (hv : v.asIso.hom ≫ f = f) (n : ℕ) :
    (v ^ n).asIso.hom ≫ f = f := by
  induction n with
  | zero => exact Category.id_comp f
  | succ n ih =>
    rw [pow_succ, Aut.mul_asIso, Iso.trans_hom, Category.assoc, ih, hv]

/-- Every automorphism of a smooth proper curve of genus at least two in
characteristic zero has finite order. -/
theorem isOfFinOrder_of_two_le_genusFF
    {K F : Type u} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    [IsCurveOver K F] (M : CurveModel K F) (hg : 2 ≤ genusFF K F)
    (v : Aut M.C) (hv : v.asIso.hom ≫ M.toBase = M.toBase) : IsOfFinOrder v := by
  have hunit : IsUnit ((2 : ℕ) : K) :=
    isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (by decide : (2 : ℕ) ≠ 0))
  obtain ⟨n, hn, ε, hε⟩ := M.exists_periodicPoint_of_two_le_genusFF 2 hunit hg v hv
  let w := v ^ n
  have hw : w.asIso.hom ≫ M.toBase = M.toBase :=
    automorphism_power_commutes M.toBase v hv n
  have : GeometricallyIntegral M.toBase := geometricallyIntegral_of_isAlgClosed M.toBase
  let J := PUnit.{u+1}
  let s : J → (Spec (.of K) ⟶ M.C) := fun _ => ε.val
  have hs : ∀ j, s j ≫ M.toBase = 𝟙 _ := fun _ => ε.property
  have hd : Function.Injective (fun j => s j (IsLocalRing.closedPoint K)) :=
    fun a b _ => Subsingleton.elim a b
  have hg' : geometricGenus K M.toBase = genusFF K F := by
    let : Algebra K M.C.functionField := M.functionFieldAlgebra
    exact (geometricGenus_eq_nativeFunctionField K M.toBase).trans
      (genusFF_eq_of_algEquiv M.ffAlgEquiv).symm
  have hHyper : 2 < 2 * geometricGenus K M.toBase + Fintype.card J := by
    rw [hg']
    omega
  have : IsClosedImmersion ε.val :=
    isClosedImmersion_of_comp_eq_id M.toBase ε.val ε.property
  have : Nonempty (s PUnit.unit).ker.supportComplement := by
    refine ⟨⟨genericPoint M.C, ?_⟩⟩
    change genericPoint M.C ∉ (ε.val.ker.support : Set M.C)
    rw [Scheme.Hom.support_ker, ε.val.isClosedEmbedding.isClosed_range.closure_eq]
    rintro ⟨x, hx⟩
    apply M.closed_ne_generic (pointEquivClosedPoint M.toBase ε)
    exact (congrArg ε.val (Subsingleton.elim _ x)).trans hx
  let S := {E : M.C ≅ M.C // E.hom ≫ M.toBase = M.toBase ∧ ∀ i, s i ≫ E.hom = s i}
  have : Finite S := finite_markedProperCurveIso_of_hyperbolic M.toBase M.toBase
    s s hs hs hd hd PUnit.unit hHyper
  have hfix (r : ℕ) : ε.val ≫ (w ^ r).asIso.hom = ε.val := by
    induction r with
    | zero => exact Category.comp_id ε.val
    | succ r ih =>
      rw [pow_succ', Aut.mul_asIso, Iso.trans_hom, ← Category.assoc, ih]
      exact hε
  let f : ℕ → S := fun r => ⟨(w ^ r).asIso,
    automorphism_power_commutes M.toBase w hw r, fun _ => hfix r⟩
  obtain ⟨r, t, hrt, he⟩ := Finite.exists_ne_map_eq_of_infinite f
  have he' : w ^ r = w ^ t := Aut.isoEquiv.injective (congrArg Subtype.val he)
  apply IsOfFinOrder.of_pow (n := n) _ hn.ne'
  by_contra h
  exact hrt (injective_pow_iff_not_isOfFinOrder.mpr h he')

end AnabelianGeometry.WeightFiltration

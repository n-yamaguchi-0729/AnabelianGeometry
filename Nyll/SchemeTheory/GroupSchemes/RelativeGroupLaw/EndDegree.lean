/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.FlatRank
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Nyll.SchemeTheory.GroupSchemes.RelativeGroupLaw.Basic
public import Nyll.SchemeTheory.GroupSchemes.RelativeGroupLaw.Kernel
public import Nyll.SchemeTheory.CategoryTheory.SchemeHomOver

public import StacksFrontier.AlgebraicGeometry.FiniteLocallyFreeRank.Comp

import Mathlib.AlgebraicGeometry.Noetherian

/-! # Degree of a relative endomorphism

Use Stacks finite locally free morphisms of specified rank. Restriction to
the unit preserves the specified rank, and composition multiplies it.
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra

namespace NeronModelInfra

variable {B X : Scheme.{u}} {f : X ⟶ B}

/-- Iterate right composition, starting at the identity of the slice. -/
def schemeHomOverNpow (β : SchemeHomOver f f) : ℕ → SchemeHomOver f f :=
  Nat.rec (motive := fun _ => SchemeHomOver f f) (schemeHomOverId f)
    (fun _ previous => schemeHomOverComp previous β)

@[simp] theorem schemeHomOverNpow_zero (β : SchemeHomOver f f) :
    schemeHomOverNpow β 0 = schemeHomOverId f := rfl

@[simp] theorem schemeHomOverNpow_succ (β : SchemeHomOver f f) (i : ℕ) :
    schemeHomOverNpow β (i + 1) = schemeHomOverComp (schemeHomOverNpow β i) β := rfl

end NeronModelInfra

namespace GoodReductionJacobian
namespace RelativeGroupLaw

section General

variable {R : Type u} [CommRing R] {A : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of R)}

/-- Use the point law with the supplied commutativity witness. -/
@[reducible]
def pointCommGroup (G : RelativeGroupLaw R f) (hc : G.IsCommutative) {T : Scheme.{u}}
    (t : T ⟶ Spec (CommRingCat.of R)) : CommGroup (SchemeHomOver t f) :=
  { toGroup := G.pointGroup t
    mul_comm := hc t }

section PointEvaluationMultiplication

variable (L : RelativeGroupLaw R f)

local infixl:80 " ⊚ " => NeronModelInfra.schemeHomOverComp

theorem pointEval_nsmul_mul (hc : L.IsCommutative) (n : ℕ) {T : Scheme.{u}}
    (t : T ⟶ Spec (CommRingCat.of R))
    (x y : SchemeHomOver t f) :
    (L.mul t x y) ⊚ (L.nsmul f n RelativeGroupLaw.idPoint) =
      L.mul t (x ⊚ L.nsmul f n RelativeGroupLaw.idPoint) (y ⊚ L.nsmul f n RelativeGroupLaw.idPoint)
        := by
  let _ := L.pointCommGroup hc t
  have ev (z : SchemeHomOver t f) :
      z ⊚ (L.nsmul f n idPoint) = L.nsmul t n z :=
    Subtype.ext (L.nsmul_point_coe n z).symm
  rw [ev, ev, ev]
  exact mul_pow x y n

end PointEvaluationMultiplication

/-- Multiply the coefficient powers of all the iterates in the degree range. -/
def endAeval (G : RelativeGroupLaw R f) (hc : G.IsCommutative) (β : SchemeHomOver f f)
    (p : Polynomial ℤ) : SchemeHomOver f f :=
  let _ := G.pointCommGroup hc f
  (Finset.range (p.natDegree + 1)).prod fun k => (NeronModelInfra.schemeHomOverNpow β k) ^ p.coeff k

theorem endAeval_X (G : RelativeGroupLaw R f) (hc : G.IsCommutative) (β : SchemeHomOver f f) :
    G.endAeval hc β Polynomial.X = β := by
  let _ := G.pointCommGroup hc f
  simp only [endAeval, Polynomial.natDegree_X, Finset.prod_range_succ, Finset.prod_range_zero,
    Polynomial.coeff_X_zero, Polynomial.coeff_X_one, zpow_zero, zpow_one, _root_.one_mul,
    schemeHomOverNpow_succ, schemeHomOverNpow_zero, NeronModelInfra.schemeHomOverComp_id_left]

/-- Inverse image of the endomorphism along the unit. -/
abbrev endKer (G : RelativeGroupLaw R f) (β : SchemeHomOver f f) : Scheme.{u} :=
  (G.unitInverseImage β.val).left

/-- Structure morphism of the kernel of an endomorphism. -/
abbrev endKerStr (G : RelativeGroupLaw R f) (β : SchemeHomOver f f) :
    G.endKer β ⟶ Spec (CommRingCat.of R) :=
  (G.unitInverseImage β.val).hom

/-- Inclusion of the kernel into the ambient scheme. -/
abbrev endKerι (G : RelativeGroupLaw R f) (β : SchemeHomOver f f) : G.endKer β ⟶ A :=
  pullback.fst β.val (G.one (𝟙 _)).val

theorem endKer_nsmul_idPoint (G : RelativeGroupLaw R f) (n : ℕ) :
    G.endKer (G.nsmul f n idPoint) = G.schemeKer n :=
  rfl

theorem endKer_cartesian (G : RelativeGroupLaw R f) (β : SchemeHomOver f f) :
    IsPullback (G.endKerι β) (G.endKerStr β) β.val (G.one (𝟙 _)).val :=
  IsPullback.of_hasPullback _ _

theorem endKerι_comp (G : RelativeGroupLaw R f) (β : SchemeHomOver f f) :
    G.endKerι β ≫ β.val = G.endKerStr β ≫ (G.one (𝟙 (Spec (CommRingCat.of R)))).val :=
  (G.endKer_cartesian β).w

theorem endKerι_comp_base (G : RelativeGroupLaw R f) (β : SchemeHomOver f f) :
    G.endKerι β ≫ f = G.endKerStr β := by
  have eq := congrArg (· ≫ f) (G.endKerι_comp β)
  simpa only [Category.assoc, β.property, (G.one (𝟙 _)).property, Category.comp_id] using eq

end General

section Field

variable {K : Type u} [Field K] {A : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of K)}

/-- Rank at the closed point of the unit fibre, extended by zero outside the finite case. -/
def endDegree (G : RelativeGroupLaw K f) (β : SchemeHomOver f f) : ℕ := by
  classical
  exact if IsFinite (G.endKerStr β) then (G.endKerStr β).finrank (IsLocalRing.closedPoint K) else 0

theorem endDegree_of_isFinite (G : RelativeGroupLaw K f) (β : SchemeHomOver f f)
    [h : IsFinite (G.endKerStr β)] :
    G.endDegree β = (G.endKerStr β).finrank (IsLocalRing.closedPoint K) :=
  by rw [endDegree, ite_eq_left h]

theorem endDegree_of_not_isFinite (G : RelativeGroupLaw K f) (β : SchemeHomOver f f)
    (h : ¬ IsFinite (G.endKerStr β)) : G.endDegree β = 0 :=
  by rw [endDegree, ite_eq_right h]

instance isIso_endKerStr_schemeHomOverId (G : RelativeGroupLaw K f) :
    IsIso (G.endKerStr (schemeHomOverId f)) :=
  by
    have : IsIso (schemeHomOverId f).val := inferInstanceAs (IsIso (𝟙 A))
    exact (G.endKer_cartesian (schemeHomOverId f)).isIso_snd_of_isIso

theorem endDegree_schemeHomOverId (G : RelativeGroupLaw K f) :
    G.endDegree (schemeHomOverId f) = 1 :=
  (G.endDegree_of_isFinite (schemeHomOverId f)).trans
    (congrFun (Scheme.Hom.finrank_eq_one_of_isIso (G.endKerStr (schemeHomOverId f))) _)

open Stacks.Morphisms

/-- Stacks 02KA transfers a specified rank to the kernel. No connectedness is needed here. -/
theorem endDegree_of_rank (G : RelativeGroupLaw K f) (β : SchemeHomOver f f)
    [IsFinite β.val] [Flat β.val] (r : ℕ) [IsFiniteLocallyFreeOfRank β.val r] :
    G.endDegree β = r := by
  have hr : IsFiniteLocallyFreeOfRank (G.endKerStr β) r :=
    IsFiniteLocallyFreeOfRank.of_isPullback (G.endKer_cartesian β)
  have : IsFinite (G.endKerStr β) :=
    MorphismProperty.of_isPullback (P := @IsFinite) (G.endKer_cartesian β) inferInstance
  exact (G.endDegree_of_isFinite β).trans
    ((isFiniteLocallyFreeOfRank_iff_forall_finrank_eq _ r).mp hr _)

/-- Read the constant rank at any chosen point. -/
theorem rank_at_point [LocallyOfFiniteType f] [PreconnectedSpace A]
    (β : SchemeHomOver f f) [IsFinite β.val] [Flat β.val] (x : A) :
    IsFiniteLocallyFreeOfRank β.val (β.val.finrank x) := by
  have : IsLocallyNoetherian A := LocallyOfFiniteType.isLocallyNoetherian f
  have : LocallyOfFinitePresentation β.val := inferInstance
  exact (isFiniteLocallyFreeOfRank_iff_forall_finrank_eq _ _).mpr fun y =>
    (Scheme.Hom.isLocallyConstant_finrank β.val).apply_eq_of_preconnectedSpace y x

end Field

open Stacks.Morphisms

theorem surjective_and_endDegree_eq_finrank_of_isFinite_of_flat
    (K : Type u) [Field K] {A : Scheme.{u}} (f : A ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType
      f]
    [PreconnectedSpace A] (L : RelativeGroupLaw K f) (β : SchemeHomOver f f)
    [IsFinite β.val] [Flat β.val] :
    Function.Surjective β.val ∧ 0 < L.endDegree β ∧
      ∀ x : A, L.endDegree β = Scheme.Hom.finrank β.val x := by
  let x := (L.one (𝟙 _)).val (IsLocalRing.closedPoint K)
  let r := β.val.finrank (β.val x)
  have hr : IsFiniteLocallyFreeOfRank β.val r := rank_at_point β (β.val x)
  have eq := L.endDegree_of_rank β r
  have rank := (isFiniteLocallyFreeOfRank_iff_forall_finrank_eq _ _).mp hr
  have pos : 1 ≤ r := Scheme.Hom.one_le_finrank_map β.val x
  have surj := (Scheme.Hom.one_le_finrank_iff_surjective β.val).mp
    (fun y => le_trans pos (rank y).symm.le)
  exact ⟨surj.surj, le_trans pos eq.symm.le, fun y => eq.trans (rank y).symm⟩

theorem endDegree_schemeHomOverComp_of_isFinite_of_flat
    (K : Type u) [Field K] {A : Scheme.{u}} (f : A ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType
      f]
    [PreconnectedSpace A] (L : RelativeGroupLaw K f) (β γ : SchemeHomOver f f)
    [IsFinite β.val] [Flat β.val] [IsFinite γ.val] [Flat γ.val] :
    L.endDegree (NeronModelInfra.schemeHomOverComp β γ) = L.endDegree β * L.endDegree γ := by
  let x := (L.one (𝟙 _)).val (IsLocalRing.closedPoint K)
  have hβ := rank_at_point β x
  have hγ := rank_at_point γ x
  rw [L.endDegree_of_rank β (β.val.finrank x), L.endDegree_of_rank γ (γ.val.finrank x)]
  have : IsFinite (NeronModelInfra.schemeHomOverComp β γ).val :=
    inferInstanceAs (IsFinite (β.val ≫ γ.val))
  have : Flat (NeronModelInfra.schemeHomOverComp β γ).val :=
    inferInstanceAs (Flat (β.val ≫ γ.val))
  have : IsFiniteLocallyFreeOfRank (NeronModelInfra.schemeHomOverComp β γ).val
      (β.val.finrank x * γ.val.finrank x) :=
    isFiniteLocallyFreeOfRank_comp β.val γ.val _ _
  exact L.endDegree_of_rank (NeronModelInfra.schemeHomOverComp β γ) _

end RelativeGroupLaw
end GoodReductionJacobian

end

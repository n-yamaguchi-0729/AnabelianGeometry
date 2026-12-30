/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.OriginalParameterLiftAfterCoefficientChange
public import Mathlib.RingTheory.Adjoin.FG

/-! # Affine parameter algebras on varying coefficient stages -/

public section

noncomputable section

open IsLocalRing
open scoped TensorProduct

namespace AnabelianGeometry.WeightFiltration

/-- A finite-type affine parameter algebra with finite étale generic fibre,
over a specified enlargement of an initial coefficient ring. -/
structure AffineParameterStage {E : Type} [Field E] (R : Subalgebra ℤ E) where
  /-- The coefficient ring of the equations. -/
  coeff : Subalgebra ℤ E
  /-- The base of the original models is included. -/
  contains : R ≤ coeff
  /-- The enlarged coefficient ring is still of finite type. -/
  fg : coeff.FG
  /-- The actual parameter algebra. -/
  parameter : Type
  /-- The ring operations of this algebra. -/
  [ring : CommRing parameter]
  /-- Its given coefficient map. -/
  [algebra : Algebra coeff parameter]
  /-- The equations are of finite type. -/
  finiteType : Algebra.FiniteType coeff parameter
  /-- Finiteness over the generic coefficient field. -/
  genericFinite : Module.Finite E (E ⊗[coeff] parameter)
  /-- Étaleness over the generic coefficient field. -/
  genericEtale : Algebra.Etale E (E ⊗[coeff] parameter)

namespace AffineParameterStage

variable {E : Type} [Field E] {R : Subalgebra ℤ E}

/-- A common coefficient map extends to the parameter stage and each
residue point over it lifts without changing that extension. -/
@[expose] def LiftsAt (P : AffineParameterStage R) {A : Type} [CommRing A]
    [IsLocalRing A] (η : R →+* A) : Prop :=
  let _ := P.ring
  let _ := P.algebra
  ∃ γ : P.coeff →+* A, γ.comp (Subalgebra.inclusion P.contains).toRingHom = η ∧
    ∀ u : P.parameter →+* ResidueField A,
      u.comp (algebraMap P.coeff P.parameter) = (residue A).comp γ →
      ∃ z : P.parameter →+* A, z.comp (algebraMap P.coeff P.parameter) = γ ∧
        (residue A).comp z = u

/-- Scalar extension to a common coefficient ring preserves the two
finiteness properties and étaleness of the generic fibre. -/
theorem scalarExtension (P : AffineParameterStage R) (S : Subalgebra ℤ E)
    [Algebra P.coeff S] [IsScalarTower P.coeff S E] :
    let _ := P.ring
    let _ := P.algebra
    let B := S ⊗[P.coeff] P.parameter
    Algebra.FiniteType S B ∧ Module.Finite E (E ⊗[S] B) ∧ Algebra.Etale E (E ⊗[S] B) := by
  dsimp only
  let := P.ring
  let := P.algebra
  let : Algebra.FiniteType P.coeff P.parameter := P.finiteType
  let : Module.Finite E (E ⊗[P.coeff] P.parameter) := P.genericFinite
  let : Algebra.Etale E (E ⊗[P.coeff] P.parameter) := P.genericEtale
  let e := (Algebra.TensorProduct.cancelBaseChange P.coeff S E E P.parameter).symm
  exact ⟨inferInstance, Module.Finite.equiv e.toLinearEquiv, Algebra.Etale.of_equiv e⟩

/-- A common coefficient ring can contain all the separate equation rings'
coefficients and invert a requested nonzero element of the initial base. -/
theorem exists_common_coefficients (hR : R.FG) {I : Type} [Finite I]
    (P : I → AffineParameterStage R) (r : R) (hr : r ≠ 0) :
    ∃ (S : Subalgebra ℤ E) (hRS : R ≤ S), S.FG ∧ (∀ i, (P i).coeff ≤ S) ∧
      IsUnit (Subalgebra.inclusion hRS r) := by
  classical
  let : Fintype I := Fintype.ofFinite I
  let C (i : I) := (P i).coeff
  have hsup (F : Finset I) : (F.sup C).FG := by
    induction F using Finset.induction_on with
    | empty => simpa only [Finset.sup_empty] using (Subalgebra.fg_bot : (⊥ : Subalgebra ℤ E).FG)
    | insert i F _ h => rw [Finset.sup_insert]; exact (P i).fg.sup h
  let w := (r : E)⁻¹
  let B := Algebra.adjoin ℤ ({w} : Set E)
  have hB : B.FG := by
    simpa only [Finset.coe_singleton] using Subalgebra.fg_adjoin_finset (R := ℤ) ({w} : Finset E)
  let S := (R ⊔ Finset.univ.sup C) ⊔ B
  have hRS : R ≤ S := le_sup_left.trans le_sup_left
  have hw : w ∈ S := (show B ≤ S from le_sup_right)
    (Algebra.subset_adjoin (Set.mem_singleton w))
  have hne : (r : E) ≠ 0 := fun h => hr (Subtype.ext h)
  refine ⟨S, hRS, (hR.sup (hsup Finset.univ)).sup hB, ?_, ?_⟩
  · intro i
    exact (Finset.le_sup (f := C) (Finset.mem_univ i)).trans (le_sup_right.trans le_sup_left)
  · exact isUnit_iff_exists_inv.mpr ⟨⟨w, hw⟩, Subtype.ext (mul_inv_cancel₀ hne)⟩

end AffineParameterStage

end AnabelianGeometry.WeightFiltration

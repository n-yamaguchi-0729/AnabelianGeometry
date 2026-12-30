/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Horizontal.NormValue
public import Nyll.NeukirchUchida.Horizontal.ArithmeticRestriction
public import Nyll.NeukirchUchida.Horizontal.GermField

/-! # Conjugate reductions with values in a common field of constants -/

@[expose] public section

namespace Nyll.NeukirchUchida.Horizontal

open IsLocalRing

variable {Ω K L A B : Type*} [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω]
    [Field K] [Field L] [Field A] [Field B] [Algebra K A] [Algebra L B]
    {φ : Gal(A/K) ≃ₜ* Gal(B/L)}

namespace Matched

variable (Q : Matched φ)

scoped instance charLeft : CharZero (ResidueField Q.U) :=
  charZero_of_injective_algebraMap
    (algebraMap (ResidueField (Q.U.comap (algebraMap K A))) (ResidueField Q.U)).injective

scoped instance charRight : CharZero (ResidueField Q.W) :=
  charZero_of_injective_algebraMap
    (algebraMap (ResidueField (Q.W.comap (algebraMap L B))) (ResidueField Q.W)).injective

scoped instance algebraicLeft [IsGalois K A] : Algebra.IsAlgebraic ℚ (ResidueField Q.U) :=
  algebraic_over_rat Q.U K

scoped instance algebraicRight [IsGalois L B] : Algebra.IsAlgebraic ℚ (ResidueField Q.W) :=
  algebraic_over_rat Q.W L

end Matched

variable (i : Ω →+* A) (U : ValuationSubring A)
    [CharZero (ResidueField U)] [Algebra.IsAlgebraic ℚ (ResidueField U)]

/-- Reduction followed by identification on algebraic constants. -/
noncomputable def constantValue : U →+* Ω :=
  (constantEquiv i U).symm.toRingHom.comp (residue U)

/-- On a subfield, first include its residue in the residue of the
ambient valuation. -/
noncomputable def subfieldValue (E : Type*) [Field E] [Algebra E A] :
    ResidueField (U.comap (algebraMap E A)) →+* Ω :=
  (constantEquiv i U).symm.toRingHom.comp
    (algebraMap (ResidueField (U.comap (algebraMap E A))) (ResidueField U))

theorem subfieldValue_apply {E : Type*} [Field E] [Algebra E A]
    (x : U.comap (algebraMap E A)) :
    subfieldValue i U E (residue _ x) = constantValue i U (U.comapHom (algebraMap E A) x) := rfl

/-- A change of coordinates acts also on the algebraic constants.
Accounting for that action is essential when taking products. -/
theorem constantValue_conjugate [CharZero A] (g : Gal(A/ℚ))
    (S : ValuationSubring A) [CharZero (ResidueField S)]
    [Algebra.IsAlgebraic ℚ (ResidueField S)]
    (hs : S = U.comap g.toRingEquiv.toRingHom) (a : S) (b : U) (he : g (a : A) = b) :
    constantValue i U b = constantsAction ℚ i g (constantValue i S a) := by
  subst S
  let V := U.comap g.toRingEquiv.toRingHom
  let f := U.comapHom g.toRingEquiv.toRingHom
  let r := ResidueField.map f
  have hr (x : Ω) : r (constantEquiv i V x) =
      constantEquiv i U (constantsAction ℚ i g x) :=
    congrArg (residue U) (Subtype.ext (constantsAction_apply ℚ i g x).symm)
  apply (constantEquiv i U).injective
  rw [← hr]
  change constantEquiv i U ((constantEquiv i U).symm (residue U b)) =
    r (constantEquiv i V ((constantEquiv i V).symm (residue V a)))
  rw [RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply]
  exact congrArg (residue U) (Subtype.ext he.symm)

end Nyll.NeukirchUchida.Horizontal

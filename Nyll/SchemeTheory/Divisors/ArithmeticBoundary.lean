/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.Geometrically.Integral
public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Nyll.SchemeTheory.Divisors.Basic
public import Nyll.SchemeTheory.FiniteEtale.Basic
public import Nyll.SchemeTheory.Normalization.Normal

/-!
# Arithmetic boundary conditions

This file records the scheme-theoretic data used to state boundary conditions
over an integral base, directly on the closed subschemes defined by
irreducible components.

The condition uses local Noetherianity rather than a finite-type or Nagata
hypothesis.  The base is an arbitrary integral scheme; its generic point
specifies the generic fibres occurring below.
-/

@[expose] public section

noncomputable section

open CategoryTheory TopologicalSpace

namespace AlgebraicGeometry

universe u

namespace Scheme

/-- The reduced closed subscheme carried by an irreducible component.

Unlike `Scheme.irreducibleComponent`, this construction uses the reduced
induced structure and therefore does not require the ambient scheme to be
globally Noetherian. -/
noncomputable def reducedIrreducibleComponent (X : Scheme.{u})
    (Z : Set X) (hZ : Z ∈ irreducibleComponents X) : Scheme.{u} :=
  (IdealSheafData.vanishingIdeal
    ⟨Z, isClosed_of_mem_irreducibleComponents Z hZ⟩).subscheme

/-- The closed immersion of a reduced irreducible component into its ambient
scheme. -/
noncomputable def reducedIrreducibleComponentι (X : Scheme.{u})
    (Z : Set X) (hZ : Z ∈ irreducibleComponents X) :
    X.reducedIrreducibleComponent Z hZ ⟶ X :=
  (IdealSheafData.vanishingIdeal
    ⟨Z, isClosed_of_mem_irreducibleComponents Z hZ⟩).subschemeι

instance (X : Scheme.{u}) (Z : Set X) (hZ : Z ∈ irreducibleComponents X) :
    IsClosedImmersion (X.reducedIrreducibleComponentι Z hZ) := by
  exact inferInstanceAs
    (IsClosedImmersion
      (IdealSheafData.vanishingIdeal
        (X := X) ⟨Z, isClosed_of_mem_irreducibleComponents Z hZ⟩).subschemeι)

@[simp]
lemma reducedIrreducibleComponentι_apply (X : Scheme.{u})
    (Z : Set X) (hZ : Z ∈ irreducibleComponents X)
    (z : X.reducedIrreducibleComponent Z hZ) :
    X.reducedIrreducibleComponentι Z hZ z = z.val :=
  rfl

namespace IdealSheafData

variable {X S : Scheme.{u}}

/-- The structural morphism from the reduced subscheme carried by an
irreducible component of an ideal-sheaf subscheme. -/
noncomputable def componentToBase (I : X.IdealSheafData) (p : X ⟶ S)
    (Z : Set I.subscheme) (hZ : Z ∈ irreducibleComponents I.subscheme) :
    I.subscheme.reducedIrreducibleComponent Z hZ ⟶ S :=
  I.subscheme.reducedIrreducibleComponentι Z hZ ≫ I.subschemeι ≫ p

end IdealSheafData

namespace EffectiveCartierDivisor

variable {X S : Scheme.{u}}

/-- Every irreducible component of the divisor dominates the base. -/
def IsHorizontalOver (D : EffectiveCartierDivisor X) (p : X ⟶ S) : Prop :=
  ∀ (Z : Set D.val.subscheme) (hZ : Z ∈ irreducibleComponents D.val.subscheme),
    DenseRange (D.val.componentToBase p Z hZ)

/-- Every irreducible component contains a point of the prescribed residue
characteristic where the whole divisor has normal crossings. -/
def HasNormalCrossingPointOfResidueCharacteristicOnEachComponent
    (D : EffectiveCartierDivisor X) (q : ℕ) : Prop :=
  ∀ (Z : Set D.val.subscheme) (_hZ : Z ∈ irreducibleComponents D.val.subscheme),
    ∃ x : D.val.subscheme,
      x ∈ Z ∧
        ringChar (X.residueField (D.val.subschemeι x)) = q ∧
          D.IsNormalCrossingsAt (D.val.subschemeι x)

/-- The morphism to the arithmetic base from a reduced component of the
pullback of a divisor along a finite etale cover. -/
noncomputable def pulledBackComponentToBase
    (D : EffectiveCartierDivisor X) (p : X ⟶ S) (Y : FiniteEtale X)
    (Z : Set (D.val.comap Y.hom).subscheme)
    (hZ : Z ∈ irreducibleComponents (D.val.comap Y.hom).subscheme) :
    (D.val.comap Y.hom).subscheme.reducedIrreducibleComponent Z hZ ⟶ S :=
  (D.val.comap Y.hom).componentToBase (Y.hom ≫ p) Z hZ

end EffectiveCartierDivisor

end Scheme

end AlgebraicGeometry

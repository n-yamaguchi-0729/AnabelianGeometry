/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Local.MatchedLimit
public import Nyll.NeukirchUchida.Local.AdditiveRestriction

/-! # Simultaneous additive isometries -/

public section

namespace Nyll.NeukirchUchida.Local

open LocalFieldTheory LocalFieldTheory.IsNonarchimedeanLocalField
open scoped ValuativeRel

variable {K L : Type*} [Field K] [Field L]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]

open GaloisLevel

variable {A B : Type*} [Field A] [Field B] [Algebra K A] [Algebra L B]
    [IsSepClosure K A] [IsSepClosure L B] {φ : Gal(A/K) ≃ₜ* Gal(B/L)}
    {D : FiniteGaloisIntermediateField K A} {C : FiniteGaloisIntermediateField L B}

open Filter IntermediateField
open scoped Topology

/-- Simultaneously choose additive isometries over all matched levels.
Larger witnesses eventually agree on overlaps, so a common ultrafilter
gives genuine agreement for all the limits. -/
theorem FiniteUpper.compatible_additive (h : FiniteUpper φ) :
    ∃ f : ∀ (D : FiniteGaloisIntermediateField K A)
        (C : FiniteGaloisIntermediateField L B) (m : Matches φ D C), AdditiveAt m,
      ∀ (D : FiniteGaloisIntermediateField K A) (C : FiniteGaloisIntermediateField L B)
        (m : Matches φ D C) (E : FiniteGaloisIntermediateField K A)
        (F : FiniteGaloisIntermediateField L B) (n : Matches φ E F)
        (x : C) (y : F), (x : B) = y →
        ((f D C m).iso x : A) = ((f E F n).iso y : A) := by
  classical
  choose R hr using exists_match φ
  let w := fun i ↦ Classical.choice (h.additiveAt (hr i))
  let a (D : FiniteGaloisIntermediateField K A) (C : FiniteGaloisIntermediateField L B)
      (m : Matches φ D C) (i : FiniteGaloisIntermediateField K A) : AdditiveAt m :=
    if hi : D ≤ i then (w i).restrict m hi else (w D).restrict m le_rfl
  obtain ⟨u, hu⟩ := (exists_ultrafilter_iff
    (f := atTop (α := FiniteGaloisIntermediateField K A))).mpr inferInstance
  let := ambientNorm K A
  choose f hf using fun D C m ↦ AdditiveAt.limit u (a D C m)
  refine ⟨f, ?_⟩
  intro D C m E F n x y hxy
  apply tendsto_nhds_unique_of_eventuallyEq (hf D C m x) (hf E F n y)
  apply hu
  filter_upwards [eventually_ge_atTop D, eventually_ge_atTop E] with i hi hj
  dsimp only [a]
  rw [dite_eq_left hi, dite_eq_left hj]
  let p := inclusion (show C.toIntermediateField ≤ (R i).toIntermediateField from
    m.mono (hr i) hi)
  let q := inclusion (show F.toIntermediateField ≤ (R i).toIntermediateField from
    n.mono (hr i) hj)
  exact congrArg (fun z : R i ↦ ((w i).iso z : A)) (show p x = q y from Subtype.ext hxy)

end Nyll.NeukirchUchida.Local

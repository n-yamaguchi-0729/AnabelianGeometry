/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Local.Reconstruction

/-! # Evaluation and finite quotients of the local correspondence -/

@[expose] public section

noncomputable section

namespace Nyll.NeukirchUchida.Local

open LocalFieldTheory LocalFieldTheory.IsNonarchimedeanLocalField
open scoped ValuativeRel

variable {K L : Type*} [Field K] [Field L]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]

local notation "S" => SeparableClosure K
local notation "T" => SeparableClosure L

variable {φ : Gal(SeparableClosure K/K) ≃ₜ* Gal(SeparableClosure L/L)}

/-- The contravariant local correspondence, with no choices of
uniformizers or lifts on the input side. -/
def outerEquiv (K L : Type*) [Field K] [Field L]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L] :
    (L ≃+* K) ≃ FilteredOuter K L :=
  Equiv.ofBijective outerMap outerMap_bijective

namespace PreservesUpper

variable (h : PreservesUpper φ)

/-- The unique isomorphism of separable closures realizing the input. -/
def lift (h : PreservesUpper φ) : T ≃+* S := (filteredPointed K L φ h).exists.choose

/-- The induced isomorphism of the two local fields. -/
def base (h : PreservesUpper φ) : L ≃+* K :=
  (filteredPointed K L φ h).exists.choose_spec.1.choose

/-- Restriction of the reconstructed lift. -/
theorem lift_algebraMap (x : L) :
    h.lift (algebraMap L T x) = algebraMap K S (h.base x) :=
  (filteredPointed K L φ h).exists.choose_spec.1.choose_spec x

/-- Pointwise recovery of the given isomorphism of Galois groups. -/
theorem apply (g : Gal(S/K)) (x : T) : φ g x = h.lift.symm (g (h.lift x)) :=
  (filteredPointed K L φ h).exists.choose_spec.2 g x

/-- Conjugation recovers the actual homomorphism of topological groups. -/
theorem conjugation_lift : conjugation h.base h.lift h.lift_algebraMap = φ :=
  ContinuousMulEquiv.ext fun g ↦ AlgEquiv.ext fun x ↦ (h.apply g x).symm

/-- The recovered base field map represents precisely the given outer class. -/
theorem outerEquiv_base : outerEquiv K L h.base = ⟨Quotient.mk _ φ, h⟩ :=
  Subtype.ext ((Separable.toOuter_eq_iff h.base φ).mpr
    ⟨h.lift, h.lift_algebraMap, h.apply⟩)

/-- In particular the base field map only depends on the outer class. -/
theorem outerEquiv_symm_mk :
    (outerEquiv K L).symm ⟨Quotient.mk _ φ, h⟩ = h.base :=
  (outerEquiv K L).symm_apply_eq.mpr h.outerEquiv_base.symm

/-- The isomorphism on integral units obtained from the abelianized
filtration agrees with the inverse of the reconstructed field map. -/
theorem unitEquiv_apply (x : 𝒪[K]ˣ) :
    ((h.unitEquiv x : 𝒪[L]) : L) = h.base.symm ((x : 𝒪[K]) : K) :=
  h.unitEquiv_eq h.base h.lift h.lift_algebraMap h.apply x

/-- Agreement with the finite quotient reconstruction at every level. -/
theorem level {D : FiniteGaloisIntermediateField K S}
    {C : FiniteGaloisIntermediateField L T} (m : GaloisLevel.Matches φ D C)
    (g : Gal(D/K)) (x : C) :
    m.restrict h.lift h.apply (m.equiv g x) = g (m.restrict h.lift h.apply x) :=
  m.restrict_apply h.lift h.apply g x

end PreservesUpper

end Nyll.NeukirchUchida.Local

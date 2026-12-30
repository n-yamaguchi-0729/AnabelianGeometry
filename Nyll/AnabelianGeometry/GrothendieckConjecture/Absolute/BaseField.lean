/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.AnabelianGeometry.GrothendieckConjecture.Absolute.ScalarChange
public import Nyll.GaloisCohomology.FieldTheory.FinitelyGeneratedCharZero
public import Nyll.NeukirchUchida.FinitelyGenerated
public import Nyll.NeukirchUchida.Pointed

/-! # Recovering the ground field and matching the arithmetic projections -/

@[expose] public section

noncomputable section

universe u

open AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open CategoryTheory CategoryTheory.PreGaloisCategory Nyll.NeukirchUchida

namespace AnabelianGeometry.Absolute

variable {k l A B : Type u} [Field k] [Field l] [Field A] [Field B]
    [CharZero k] [CharZero l] [Field.FG k] [Field.FG l]
    [Algebra k A] [Algebra l B] [IsSepClosure k A] [IsSepClosure l B]
    [IsAlgClosed A] [IsAlgClosed B]

/-- Pointed reconstruction for the presentations of the two fields used
in the arithmetic fundamental groups. -/
theorem pointed (k l A B : Type u) [Field k] [Field l] [Field A] [Field B]
    [CharZero k] [CharZero l] [Field.FG k] [Field.FG l]
    [Algebra k A] [Algebra l B] [IsSepClosure k A] [IsSepClosure l B]
    [IsAlgClosed A] [IsAlgClosed B] : Pointed k l A B := by
  have : IsAlgClosure k A := ⟨inferInstance, inferInstance⟩
  have : IsAlgClosure l B := ⟨inferInstance, inferInstance⟩
  have := FieldTheory.essFiniteType_rat_of_fg k ‹Field.FG k›
  have := FieldTheory.essFiniteType_rat_of_fg l ‹Field.FG l›
  exact pointed_finitelyGenerated k l A B

/-- The contravariant ground-field isomorphism read from the arithmetic quotient. -/
def base (φ : Gal(A/k) ≃ₜ* Gal(B/l)) : l ≃+* k :=
  (pointed k l A B).base φ

/-- Without specifying any compatibility of base points, one can match
the arithmetic projections by the path for the *reconstructed* field map. -/
theorem exists_base_path (φ : Gal(A/k) ≃ₜ* Gal(B/l))
    {X : Scheme.{u}} [ConnectedSpace X]
    (f : X ⟶ Spec (.of l)) (g : X ⟶ Spec (.of k)) [GeometricallyConnected g]
    (hg : g = changeField (base φ) f)
    {Ω Ω' : Type u} [Field Ω] [Field Ω'] [IsSepClosed Ω] [IsSepClosed Ω']
    (x : Spec (.of Ω) ⟶ X) (y : Spec (.of Ω') ⟶ X) :
    ∃ t : fiber x ≅ fiber y, ∀ γ : π₁ᵉᵗ(x),
      φ (arithmeticFundamentalGroupHom k A g y (continuousConjAut t γ)) =
        arithmeticFundamentalGroupHom l B f x γ := by
  let P := pointed k l A B
  obtain ⟨t, ht⟩ := exists_semilinear_path (base φ) (P.lift φ)
    (P.lift_algebraMap φ) f g hg x y
  refine ⟨t, fun γ ↦ ?_⟩
  ext z
  rw [P.apply, ht, RingEquiv.symm_apply_apply, RingEquiv.symm_apply_apply]

end AnabelianGeometry.Absolute

/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ModuliOfCurves.Belyi.Lift
public import Nyll.EtaleFundamentalGroups.GeometricFiber.SourceIsoConjugation

/-!
# Inner deck actions lift to all geometric covers

The correction by one geometric loop is made on the fiber functor before
recovering any cover map. This makes one correction work for the whole
diagram.
-/

@[expose] public noncomputable section

namespace Nyll.ModuliOfCurves.Belyi

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale

universe u

variable {X Y : Scheme.{u}} {Ω : Type u} [Field Ω] [IsSepClosed Ω]

omit [IsSepClosed Ω] in
private theorem pointed_conjugation (θ : Y ⟶ Y) (x y : Spec (.of Ω) ⟶ Y)
    (h : x ≫ θ = y) (a : Aut (fiber x)) :
    (eqToIso (congrArg fiber h)).conjAut (fundamentalGroupHom θ x a) =
      pointedFundamentalGroupHom θ x y h a := by
  subst y
  rfl

private theorem loop_conjugation {C : Type*} [Category C] {U : C} (a b : Aut U) :
    b.asIso.conjAut a = b * a * b⁻¹ := by
  apply Aut.ext
  apply Iso.ext
  rfl

/-- An inner action of a deck transformation on the embedded geometric
group gives compatible lifts on all finite étale covers of the geometric base. -/
theorem natural_lifts_of_deck [ConnectedSpace Y]
    (p : Y ⟶ X) (θ : Y ⟶ Y) (hθ : θ ≫ p = p) (x : Spec (.of Ω) ⟶ Y)
    (e : Spec (.of Ω) ≅ Spec (.of Ω)) (hx : e.hom ≫ x = x ≫ θ)
    (hj : Function.Injective (fundamentalGroupHom p x))
    (hi : let hz : e.hom ≫ (x ≫ p) = x ≫ p := by
            rw [← Category.assoc, hx, Category.assoc, hθ]
          let g := Aut.of (fiberSourceIso (x ≫ p) e ≪≫ eqToIso (congrArg fiber hz))
          ∃ b : Aut (fiber x), ∀ a : Aut (fiber x),
            g⁻¹ * fundamentalGroupHom p x a * g = fundamentalGroupHom p x (b⁻¹ * a * b)) :
    HasNaturalLifts θ := by
  obtain ⟨b, hb⟩ := hi
  let t := eqToIso (congrArg fiber hx.symm) ≪≫ (fiberSourceIso x e).symm
  apply natural_lifts_of_trivial θ x (t ≪≫ b.asIso)
  intro a
  have he : t.conjAut (fundamentalGroupHom θ x a) = b⁻¹ * a * b := by
    apply hj
    rw [show t = eqToIso (congrArg fiber hx.symm) ≪≫ (fiberSourceIso x e).symm from rfl,
      Iso.trans_conjAut, pointed_conjugation θ x _ hx.symm]
    exact (fundamentalGroupHom_sourceDeck_conjugate x e p θ hθ hx a).trans (hb a)
  rw [Iso.trans_conjAut, he, loop_conjugation, ← mul_assoc, ← mul_assoc,
    mul_inv_cancel, one_mul, mul_inv_cancel_right]

end Nyll.ModuliOfCurves.Belyi

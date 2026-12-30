/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Horizontal.FiniteResidue
public import Nyll.NeukirchUchida.Horizontal.Limit

/-! # Families specializing every finite list of elements -/

@[expose] public section

namespace Nyll.NeukirchUchida.Horizontal

open Filter IsLocalRing ValuationSubring

variable {ι K A : Type*} [Field K] [Field A] {l : Filter ι} {U : ι → ValuationSubring A}

/-- Every fixed element is integral eventually. Equivalently, the family
converges to the trivial valuation. -/
def GenericFamily (l : Filter ι) (U : ι → ValuationSubring A) : Prop :=
  ∀ x : A, ∀ᶠ i in l, x ∈ U i

theorem GenericFamily.units (h : GenericFamily l U) (x : Aˣ) :
    ∀ᶠ i in l, x ∈ (U i).unitGroup := (Eventually.and (h x) (h (x : A)⁻¹)).mono
  fun _ hi ↦ unit_at_iff.mpr hi

theorem GenericFamily.comap (h : GenericFamily l U) (f : K →+* A) :
    GenericFamily l (fun i ↦ (U i).comap f) := fun x ↦ h (f x)

theorem GenericFamily.mono (h : GenericFamily l U) {r : Filter ι} (hr : r ≤ l) :
    GenericFamily r U := fun x ↦ (h x).filter_mono hr

/-- Any prolongations to an algebraic extension are still generic. -/
theorem genericFamily_of_comap [Algebra K A] [Algebra.IsAlgebraic K A]
    (h : GenericFamily l (fun i ↦ (U i).comap (algebraMap K A))) : GenericFamily l U :=
  eventually_integral_algebraic K h

/-- Fixed independent coordinates remain independent after reduction at a
place. The chosen functions will be the same across a whole family. -/
def IndependentAt {d : ℕ} (V : ValuationSubring A) (t : Fin d → A) : Prop :=
  ∃ _ : CharZero (ResidueField V), ∃ s : Fin d → V, (∀ j, (s j : A) = t j) ∧
    AlgebraicIndependent ℚ (fun j ↦ residue V (s j))

/-- A field of constants in a valuation ring supplies such coordinates. -/
theorem independentAt_of_field [CharZero K] {d : ℕ} (f : K →+* A)
    {V : ValuationSubring A} (h : ∀ x, f x ∈ V)
    {x : Fin d → K} (hi : AlgebraicIndependent ℚ x) : IndependentAt V (f ∘ x) := by
  let g := (residue V).comp (f.codRestrict V h)
  have : CharZero (ResidueField V) := charZero_of_injective_ringHom g.injective
  exact ⟨inferInstance, (f.codRestrict V h) ∘ x, fun _ ↦ rfl,
    hi.map' (f := g.toRatAlgHom) g.injective⟩

end Nyll.NeukirchUchida.Horizontal

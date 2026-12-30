/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.Limits
public import Nyll.NeukirchUchida.Positive.Approximation
public import Nyll.NeukirchUchida.Positive.Isom

/-! # Finite Galois criterion in positive characteristic -/

@[expose] public section

noncomputable section

namespace Nyll.NeukirchUchida.Positive

open GaloisLevel Filter

variable {K L A B : Type*} [Field K] [Field L] [Field A] [Field B]
    [Algebra K A] [Algebra L B] [IsAlgClosure K A] [IsAlgClosure L B]

local notation "P" => perfectClosure K A
local notation "Q" => perfectClosure L B

/-- Transport of the given topological isomorphism over the two perfections. -/
def onPerfections (φ : Gal(A/K) ≃ₜ* Gal(B/L)) : Gal(A/P) ≃ₜ* Gal(B/Q) :=
  (perfectionGalois K A).trans (φ.trans (perfectionGalois L B).symm)

/-- The criterion concerns independent realizations on cofinal finite
Galois extensions of the perfections, with no transition maps. -/
def FiniteTest (φ : Gal(A/K) ≃ₜ* Gal(B/L)) : Prop :=
  letI : IsAlgClosed A := IsAlgClosure.isAlgClosed K
  letI : IsAlgClosed B := IsAlgClosure.isAlgClosed L
  letI := closure_perfection K A
  letI := closure_perfection L B
  CofinalRealization (onPerfections φ)

variable {φ : Gal(A/K) ≃ₜ* Gal(B/L)}

/-- Every actual realization supplies the finite data. -/
theorem finiteTest_of_realization (e : B ≃+* A)
    (he : ∀ (g : Gal(A/K)) (x : B), φ g x = e.symm (g (e x))) : FiniteTest φ := by
  have : IsAlgClosed A := IsAlgClosure.isAlgClosed K
  have : IsAlgClosed B := IsAlgClosure.isAlgClosed L
  have := closure_perfection K A
  have := closure_perfection L B
  exact cofinal_of_realization (φ := onPerfections φ) e (fun g ↦ he (g.restrictScalars K))

variable {k : Type*} [Field k] [Finite k] [Algebra k K] [Algebra.EssFiniteType k K]
    [Infinite K] {p : ℕ} [Fact p.Prime] [CharP k p]

include k p in
/-- Over an infinite field finitely generated over a finite field, the
finite realizations suffice to realize the original isomorphism of the
full absolute Galois groups. -/
theorem realization_iff_finite :
    (∃ e : B ≃+* A, ∀ (g : Gal(A/K)) (x : B), φ g x = e.symm (g (e x))) ↔
      FiniteTest φ := by
  refine ⟨fun ⟨e, he⟩ ↦ finiteTest_of_realization e he, fun h ↦ ?_⟩
  have : IsAlgClosed A := IsAlgClosure.isAlgClosed K
  have : IsAlgClosed B := IsAlgClosure.isAlgClosed L
  have := closure_perfection K A
  have := closure_perfection L B
  obtain ⟨f, hf⟩ := approximate (φ := onPerfections φ) h
  let u := Ultrafilter.of (atTop : Filter (FiniteGaloisIntermediateField P A))
  apply realization_of_approximation (k := k) (p := p) (u := u) (f := f)
  intro b
  filter_upwards [show ∀ᶠ i in (u : Filter _), ∀ g : Gal(A/P),
    f i (onPerfections φ g b) = g (f i b) from Ultrafilter.of_le _ (hf b)] with i hi
  exact fun g ↦ hi ((perfectionGalois K A).symm g)

variable [CharP K p]

include k in
/-- The finite criterion detects the image of the outer map. -/
theorem mem_range_outerMap_iff_finite :
    Quotient.mk (outerSetoid _ _) φ ∈ Set.range (outerMap (K := K) (L := L) (A := A) (B := B) p) ↔
      FiniteTest φ :=
  (mem_range_outerMap_iff p φ).trans (realization_iff_finite (k := k) (p := p))

include k in
/-- Surjectivity is reduced to independent finite Galois problems. -/
theorem surjective_iff_finite :
    Function.Surjective (outerMap (K := K) (L := L) (A := A) (B := B) p) ↔
      ∀ ψ : Gal(A/K) ≃ₜ* Gal(B/L), FiniteTest ψ := by
  rw [surjective_iff_realization]
  exact forall_congr' (fun _ ↦ realization_iff_finite (k := k) (p := p))

end Nyll.NeukirchUchida.Positive

/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Detection.Core
public import Nyll.NeukirchUchida.Detection.PrimeLimit
public import Nyll.NeukirchUchida.ArithmeticPlaces.Disjointness
public import Nyll.NeukirchUchida.LocalShape.Stabilizer

/-!
# Locating a closed subgroup of the rational absolute Galois group

A class of order `p` which persists on a closed subgroup can be localized
at a single prime. An element in every open subgroup of index prime to
`p`, together with its conjugates, must stabilize this prime. Disjointness
then pins down the entire subgroup.
-/

@[expose] public section

open NumberField Filter Ideal MulAction
open scoped Pointwise

namespace Nyll.NeukirchUchida.Detection

variable {A : Type*} [Field A] [CharZero A] [IsAlgClosure ℚ A]
    {D : Subgroup Gal(A/ℚ)} {p : ℕ}

/-- The finite-level local-global property needed below a base subgroup.
The same integer bounds the support at every smaller open level. -/
def FiniteDetection (p : ℕ) (B : Subgroup Gal(A/ℚ)) : Prop :=
  ∀ U : OpenSubgroup Gal(A/ℚ), U.toSubgroup ≤ B →
    ∀ C : Gal(A/ℚ) → Gal(A/ℚ) → ZMod p, Cocycle (fun x y : U ↦ C x y) →
      ∃ m : ℤ, m ≠ 0 ∧ ∀ V : OpenSubgroup Gal(A/ℚ), V ≤ U →
        ¬ Boundary (fun x y : V ↦ C x y) →
          ∃ P : Ideal (𝓞 A), P.IsPrime ∧ m ∈ P.under ℤ ∧
            ¬ Boundary (fun x y : ↥(V.toSubgroup ⊓ stabilizer Gal(A/ℚ) P) ↦ C x y)

private theorem le_of_conjugates (P : Ideal (𝓞 A)) [P.IsPrime] (hp : P.under ℤ ≠ ⊥)
    {x : D} (hx : x ≠ 1) (h : ∀ g : D, (g * x * g⁻¹).val ∈ stabilizer Gal(A/ℚ) P) :
    D ≤ stabilizer Gal(A/ℚ) P := by
  have hp' : P ≠ ⊥ := fun he ↦ hp (by rw [he, under_bot])
  have hx' : x.val ∈ stabilizer Gal(A/ℚ) P := by simpa using h 1
  intro g hg
  rw [mem_stabilizer_iff]
  by_contra hn
  have hne : g • P ≠ ⊥ := by
    intro he
    exact hp' (by simpa using congrArg (g⁻¹ • ·) he)
  have hh : (g * x.val * g⁻¹) ∈ stabilizer Gal(A/ℚ) (g • P) := by
    rw [mem_stabilizer_iff, mul_smul, inv_smul_smul, mul_smul, mem_stabilizer_iff.mp hx']
  have he := Subgroup.disjoint_def.mp
    (ArithmeticPlaces.disjoint_stabilizers hne hp' hn) hh (h ⟨g, hg⟩)
  have hh' : g * x.val = g := mul_inv_eq_one.mp he
  exact hx (Subtype.ext (mul_left_cancel (hh'.trans (mul_one g).symm)))

theorem HasLocalClass.locate {B : Subgroup Gal(A/ℚ)} (hb : IsOpen (B : Set Gal(A/ℚ)))
    (h : FiniteDetection p B) (hD : IsClosed (D : Set Gal(A/ℚ))) (hd : D ≤ B)
    (hc : HasLocalClass p D) (hx : ∃ x : D, x ≠ 1 ∧ InCore p x) :
    ∃ P : Ideal (𝓞 A), P.IsPrime ∧ P.under ℤ ≠ ⊥ ∧ D ≤ stabilizer Gal(A/ℚ) P := by
  obtain ⟨c, hcc, hn, hk⟩ := hc
  obtain ⟨C, ht, he, U, hDU, hu⟩ := hcc.extend hD
  let W := U ⊓ (⟨B, hb⟩ : OpenSubgroup Gal(A/ℚ))
  have hdw : D ≤ W.toSubgroup := fun _ hg ↦ ⟨hDU hg, hd hg⟩
  have hw : Cocycle (fun x y : W ↦ C x y) :=
    hu.pull (Subgroup.inclusion (show W.toSubgroup ≤ U.toSubgroup from inf_le_left))
      (continuous_subtypeVal.subtype_mk _)
  obtain ⟨m, hm, hm'⟩ := h W (fun _ hg ↦ hg.2) C hw
  have hcn : ¬ Boundary (fun x y : D ↦ C x y) := by simpa only [he] using hn
  obtain ⟨P, hp, hp', hv⟩ := not_boundary_at_prime hD ht W hdw hm
    (fun V hdv hvw ↦ hm' V hvw fun hV ↦ hcn (Boundary.restrict (c := C) hV hdv))
  obtain ⟨x, hx, hx'⟩ := hx
  refine ⟨P, hp, hp', le_of_conjugates P hp' hx fun g ↦ ?_⟩
  have : CompactSpace D := isCompact_iff_compactSpace.mp hD.isCompact
  let S := (stabilizer Gal(A/ℚ) P).subgroupOf D
  have hs : IsClosed (S : Set D) := (decomposition_closed P).preimage continuous_subtypeVal
  apply (hx'.conj g).mem_of_nonboundary hs hk
  intro hs'
  let f : ↥(D ⊓ stabilizer Gal(A/ℚ) P) →* S :=
    (Subgroup.inclusion (show D ⊓ stabilizer Gal(A/ℚ) P ≤ D from inf_le_left)).codRestrict
      S (fun y ↦ y.property.2)
  apply hv
  have hcomp : Boundary (fun u v : ↥(D ⊓ stabilizer Gal(A/ℚ) P) ↦
      c (f u) (f v)) := hs'.pull f ((continuous_subtypeVal.subtype_mk _).subtype_mk _)
  simp only [← he] at hcomp
  exact hcomp

end Nyll.NeukirchUchida.Detection

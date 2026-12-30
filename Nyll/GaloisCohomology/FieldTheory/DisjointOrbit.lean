/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Ring.Aut
public import Nyll.GaloisCohomology.FieldTheory.DisjointCoordinates
public import Nyll.GaloisCohomology.FieldTheory.BasisExchange
public import Nyll.GaloisCohomology.FieldTheory.FiniteCoordinateOrbit
public import Nyll.GaloisCohomology.FieldTheory.CoordinateTranslation
public import Nyll.GaloisCohomology.FieldTheory.CoefficientStability

/-! # Finite orbits with a stable field of constants -/

public section

namespace GaloisCohomology

open IntermediateField

variable {k X : Type*} [Field k] [Field X] [Algebra k X] [IsAlgClosed X]
    [Infinite k] (A C : IntermediateField k X) [IsAlgClosed A] [IsAlgClosed C] {x : X}

/-- A point with finite orbit under automorphisms fixing the first
field pointwise and the second setwise is already in the first
field. Neither extension needs a bound on transcendence degree. -/
theorem mem_of_finite_orbit (h : A.LinearDisjoint C)
    (hx : {y | ∃ g : RingAut X, (∀ a ∈ A, g a = a) ∧
      (∀ z, g z ∈ C ↔ z ∈ C) ∧ g x = y}.Finite) : x ∈ A := by
  by_contra hn
  have ht : Transcendental A x := by
    intro ha
    have ha' := mem_algebraicClosure_iff.mpr ha
    rw [eq_bot_of_isAlgClosed_of_isAlgebraic (algebraicClosure A X)] at ha'
    obtain ⟨a, he⟩ := mem_bot.mp ha'
    apply hn
    rw [← he]
    exact a.property
  obtain ⟨z, hz⟩ := exists_isTranscendenceBasis k C
  have hi := h.algebraicIndependent_right hz.1
  obtain ⟨s, hsz, hs⟩ := exists_isTranscendenceBasis_superset (R := ↥A)
    (s := Set.range (C.val ∘ (Subtype.val : z → C))) hi.to_subtype_range
  obtain ⟨t, _, ht', ha, he⟩ := exists_exchange_coordinate hs ht
  let E := adjoin A (s \ {t})
  choose g hg using fun c : k ↦ exists_coordinate_translation ht' ha
    (algebraMap A E (algebraMap k A c))
  have hc (c : k) (a : A) : g c (a : X) = a := (g c).commutes (algebraMap A E a)
  let r (c : k) : X ≃ₐ[k] X :=
    AlgEquiv.ofCommutes (g c).toRingEquiv fun a ↦ hc c (algebraMap k A a)
  have hr (c : k) (a : C) (ha : a ∈ z) : ∃ b : k, r c (a : X) = a + algebraMap k X b := by
    by_cases he : (a : X) = t
    · rw [he]
      exact ⟨c, hg c⟩
    have hm : (a : X) ∈ E := subset_adjoin _ _ ⟨hsz ⟨⟨a, ha⟩, rfl⟩, he⟩
    exact ⟨0, by rw [map_zero, add_zero]; exact (g c).commutes (⟨a, hm⟩ : E)⟩
  have hf : (Set.range (fun c ↦ g c x)).Finite := by
    apply hx.subset
    rintro _ ⟨c, rfl⟩
    exact ⟨(r c).toRingEquiv, fun a ha ↦ hc c ⟨a, ha⟩, stable_of_basis_shift hz (r c) (hr c), rfl⟩
  have hinj : Function.Injective (fun c ↦ g c t) := by
    intro a b hab
    change g a t = g b t at hab
    rw [hg, hg] at hab
    exact (algebraMap k X).injective (add_left_cancel hab)
  exact Set.infinite_range_of_injective hinj
    (finite_images_of_algebraic (fun c ↦ (g c).toAlgHom) hf he)

end GaloisCohomology

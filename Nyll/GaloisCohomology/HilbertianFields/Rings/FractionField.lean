/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.HilbertianFields.Rings.Extension

/-!
# Hilbertianity and choices of fraction field

The condition on a domain is independent of the model of its fraction
field. It passes to every intermediate ring in the same field.
-/

@[expose] public section

namespace HilbertianFields

variable {R S K L : Type*} [CommRing R] [CommRing S] [Field K] [Field L]
  [Algebra R K] [Algebra R L] [IsFractionRing R K] [IsFractionRing R L]

/-- Transfer the integral parameter condition between two fraction fields. -/
theorem IsHilbertianOver.fractionField (h : IsHilbertianOver R K) :
    IsHilbertianOver R L := by
  let e := IsLocalization.algEquiv (nonZeroDivisors R) K L
  let : Algebra K L := e.toRingEquiv.toRingHom.toAlgebra
  have : IsScalarTower R K L := IsScalarTower.of_algebraMap_eq fun r => (e.commutes r).symm
  have : FiniteDimensional K L :=
    Module.Finite.of_surjective (Algebra.linearMap K L) e.surjective
  exact h.of_tendsto fun ι _ => (tendsto_hilbertFilter_iff _).mpr fun _ hx =>
    hx.of_finiteDimensional L

/-- The fraction field in the definition may be replaced by any chosen
fraction field of the domain. -/
theorem isHilbertianRing_iff [IsDomain R] :
    IsHilbertianRing R ↔ IsHilbertianOver R K :=
  ⟨fun h => IsHilbertianOver.fractionField (K := FractionRing R) h,
    fun h => h.fractionField⟩

/-- Every overring with the same fraction field is Hilbertian. -/
theorem IsHilbertianRing.overring [IsDomain R] [IsDomain S]
    (h : IsHilbertianRing R) (K : Type*) [Field K]
    [Algebra R S] [Algebra R K] [Algebra S K] [IsScalarTower R S K]
    [IsFractionRing R K] [IsFractionRing S K] : IsHilbertianRing S :=
  (isHilbertianRing_iff (K := K)).mpr ((isHilbertianRing_iff.mp h).overring S)

end HilbertianFields

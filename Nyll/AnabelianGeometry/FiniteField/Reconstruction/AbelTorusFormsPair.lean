/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelTorusCoefficients
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelTorusSlices

/-! # Boundary equations with matching coefficient supports -/

public section

universe u

namespace AlgebraicCurve.Modulus

open Divisor Divisor.ThetaCycle

variable {K F G : Type u} [Field K] [IsAlgClosed K] [Field F] [Algebra K F]
  [IsCurveOver K F] [Field G] [Algebra K G] [IsCurveOver K G] {r : ℕ}
  {A : Type*} [CommGroup A] {q p : (Fin r → Kˣ) →* A}
  {P : Fin r → Place K F} {Q : Fin r → Place K G} {e : Place K F ≃ Place K G}

local notation "pt[" v "]" => Finsupp.single v (1 : ℤ)

/-- The principal divisor correspondence identifies the two linear systems.
The Abel correspondence identifies their slices in the boundary torus. -/
theorem BoundaryTransport.exists_forms (ht : BoundaryTransport e P Q q p)
    (hpr : ∀ B : Divisor K F, IsPrincipal (Finsupp.domCongr e B) ↔ B.IsPrincipal)
    (hQ : ∀ i, Q i = e (P i)) (hr : 2 ≤ r) (hi : Function.Injective P)
    {D : Divisor K F} (hd : 0 ≤ D) (ha : ∀ i, D (P i) = 0) (he : ell D + 1 = r)
    (hz : ell (D - tupleDivisor P) = 0) :
    ∃ l m, torusSlice q l = torusSlice p m ∧ l 1 = 0 ∧ m 1 = 0 ∧
      (∀ i, l (Pi.single i 1) = 0 ↔ 0 < ell (D - tupleDivisor P + pt[P i])) ∧
      ∀ i, m (Pi.single i 1) = 0 ↔ 0 < ell (D - tupleDivisor P + pt[P i]) := by
  let i₀ : Fin r := ⟨0, by omega⟩
  let E := Finsupp.domCongr e D
  have hj : Function.Injective Q := by
    intro i j h
    rw [hQ, hQ] at h
    exact hi (e.injective h)
  have hs (i) : Finsupp.domCongr e pt[P i] = pt[Q i] := by
    rw [Finsupp.domCongr_apply, Finsupp.equivMapDomain_single, hQ]
  have hu : Finsupp.domCongr e (D - tupleDivisor P) = E - tupleDivisor Q := by
    rw [map_sub, tupleDivisor, map_sum, tupleDivisor]
    exact congrArg (E - ·) (Finset.sum_congr rfl fun i _ => hs i)
  have hel := ell_domCongr e hpr (P i₀)
  have he' : ell E + 1 = r := by rw [show ell E = ell D from hel D, he]
  have hz' : ell (E - tupleDivisor Q) = 0 := by rw [← hu, hel, hz]
  have hd' : 0 ≤ E := by
    have h := (domCongr_le_iff e 0 D).mpr hd
    rwa [map_zero] at h
  have ha' (i) : E (Q i) = 0 := by
    rw [hQ]
    exact (congrArg D (e.symm_apply_apply (P i))).trans (ha i)
  obtain ⟨l, hl⟩ := exists_boundaryForm hr hi he hz
  obtain ⟨m, hm⟩ := exists_boundaryForm hr hj he' hz'
  refine ⟨l, m, ht.slice_eq hpr hQ i₀ ha hl hm, hl.one hd ha, hm.one hd' ha',
    hl.coeff_eq_zero_iff hi hz, fun i => ?_⟩
  have hb := hel (D - tupleDivisor P + pt[P i])
  rw [map_add, hu, hs] at hb
  rw [hm.coeff_eq_zero_iff hj hz', hb]

end AlgebraicCurve.Modulus

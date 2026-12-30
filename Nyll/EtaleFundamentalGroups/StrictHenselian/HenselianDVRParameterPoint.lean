/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
public import Mathlib.Data.ZMod.Basic
public import Nyll.EtaleFundamentalGroups.StrictHenselian.SpecializationDVR

/-! # A henselian DVR through a specified prime-field parameter point -/

public section

noncomputable section

open IsLocalRing

namespace EtaleFundamentalGroups.StrictHenselian

/-- A prime-field point of a characteristic-zero domain and a prescribed
geometric generic point can be joined by a henselian DVR, keeping both
coefficient maps. The residue field is allowed to grow. -/
theorem exists_henselianDVR_at_primeFieldPoint
    {R Ω : Type} [CommRing R] [IsDomain R] [IsNoetherianRing R] [CharZero R]
    [Field Ω] [IsAlgClosed Ω] (ι : R →+* Ω) (hι : Function.Injective ι)
    {p : ℕ} [Fact p.Prime] (χ : R →+* ZMod p) :
    ∃ (A : CommRingCat.{0}) (_ : IsDomain A) (_ : HenselianLocalRing A),
      IsDiscreteValuationRing A ∧
      ∃ (η : R →+* A) (g : FractionRing A →+* Ω) (e : ZMod p →+* ResidueField A),
        g.comp ((algebraMap A (FractionRing A)).comp η) = ι ∧
        e.comp χ = (residue A).comp η := by
  let P := RingHom.ker χ
  have : P.IsPrime := RingHom.ker_isPrime χ
  let L := Localization.AtPrime P
  let j := algebraMap R L
  have hunit : ∀ t : P.primeCompl, IsUnit (ι t) := by
    intro t
    exact isUnit_iff_ne_zero.mpr fun h =>
      t.property ((hι (h.trans (map_zero ι).symm)).symm ▸ P.zero_mem)
  let φ : L →+* Ω := IsLocalization.lift hunit
  have hφ : φ.comp j = ι := RingHom.ext (IsLocalization.lift_eq hunit)
  have hker : RingHom.ker φ ≠ maximalIdeal L := by
    intro he
    have hp : (p : R) ∈ P := by
      change χ (p : R) = 0
      rw [map_natCast, ZMod.natCast_self]
    have hmem : j (p : R) ∈ RingHom.ker φ := by
      rw [he]
      exact (IsLocalization.AtPrime.to_map_mem_maximal_iff L P _).mpr hp
    have hzero : ι (p : R) = 0 :=
      (DFunLike.congr_fun hφ (p : R)).symm.trans (RingHom.mem_ker.mp hmem)
    exact (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero : (p : R) ≠ 0)
      (hι (hzero.trans (map_zero ι).symm))
  obtain ⟨A, hdom, hhensel, hdvr, _, f, g, r, _, hg, hr⟩ :=
    exists_strictlyHenselianDVRFactor_of_ker_ne_maximalIdeal φ hker
  let η := f.comp j
  let a := algebraMap R P.ResidueField
  have ha : RingHom.ker χ ≤ RingHom.ker a := (Ideal.ker_algebraMap_residueField P).symm.le
  let e := χ.liftOfSurjective (ZMod.ringHom_surjective χ) ⟨a, ha⟩
  have he : e.comp χ = a := χ.liftOfSurjective_comp (ZMod.ringHom_surjective χ) ⟨a, ha⟩
  refine ⟨A, hdom, hhensel, hdvr, η, g, r.comp e, ?_, ?_⟩
  · exact (congrArg (fun b : L →+* Ω => b.comp j) hg).trans hφ
  · rw [RingHom.comp_assoc, he]
    exact congrArg (fun b : L →+* ResidueField A => b.comp j) hr

end EtaleFundamentalGroups.StrictHenselian

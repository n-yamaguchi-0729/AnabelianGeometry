/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Brauer.OpenRestriction
public import Nyll.ClassFieldTheory.LocalClassFieldTheory.Brauer.RestrictionDegree
public import Nyll.ClassFieldTheory.LocalClassFieldTheory.Brauer.KummerEuler
public import Nyll.ClassFieldTheory.AlgebraicNumberTheory.Completion.LocalField

/-! # The intrinsic local class of a number field completion -/

public section

namespace Nyll.NeukirchUchida.Detection

open ClassFieldTheory ClassFieldTheory.Brauer NumberField IsDedekindDomain

universe u

variable {p : ℕ} [Fact p.Prime]

/-- A nonzero local Kummer class dies over every extension of degree
divisible by the prime. -/
theorem localClass_of_primitive {K : Type u} [Field K] [CharZero K]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    {ζ : Kˣ} (hζ : IsPrimitiveRoot ζ p) :
    HasLocalClass p Gal(SeparableClosure K/K) := by
  have hp : p.Prime := Fact.out
  have hn : (p : K) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  obtain ⟨y, hy⟩ := exists_localKummerH2_ne_zero K ⟨p, hp.pos⟩ hn hp.one_lt
  let x := separableMuH2ToBr K p y
  have hx : p • x = 0 := (mem_range_separableMuH2ToBr_iff K ⟨p, hp.pos⟩ hn x).mp ⟨y, rfl⟩
  refine hasLocalClass_of_torsion hζ x (fun he ↦ hy
    (separableMuH2ToBr_injective K ⟨p, hp.pos⟩ hn (he.trans (map_zero _).symm))) hx ?_
  rintro E _ ⟨m, hm⟩
  rw [restrict_eq_zero_iff_finrank_nsmul_localBrauerInvariant, hm, mul_comm, mul_smul,
    ← map_nsmul, hx, map_zero, smul_zero]

theorem completion_hasLocalClass (K : Type u) [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) (h : ∃ ζ : Kˣ, IsPrimitiveRoot ζ p) :
    HasLocalClass p Gal(SeparableClosure (v.adicCompletion K)/v.adicCompletion K) := by
  obtain ⟨ζ, hζ⟩ := h
  let : ValuativeRel (v.adicCompletion K) := finitePlaceCompletionValuativeRel K v
  let : IsNonarchimedeanLocalField (v.adicCompletion K) :=
    finitePlaceCompletionIsNonarchimedeanLocalField K v
  have : CharZero (v.adicCompletion K) :=
    charZero_of_injective_algebraMap (algebraMap K (v.adicCompletion K)).injective
  exact localClass_of_primitive (primitive_map hζ (algebraMap K (v.adicCompletion K)))

end Nyll.NeukirchUchida.Detection

/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.JacobianVarieties.WeilPairing.TateReciprocal
public import Nyll.JacobianVarieties.WeilPairing.PrimeToCharacteristicNondegeneracy
public import Nyll.JacobianVarieties.Pic0.DivisorialWeilPairingDataAlgClosed
public import Nyll.AlgebraicCurves.Models.Kummer.FiniteAdicH1
public import Nyll.AlgebraicCurves.FunctionFields.Transcendence.CurveSeparatingTranscendental

/-! # Reciprocal integral weights for curves over algebraically closed fields -/

public section

universe u

open Function

namespace AlgebraicCurve.CurveModel

variable {K F : Type u} [Field K] [IsAlgClosed K] [Field F] [Algebra K F]
    [IsCurveOver K F] [Algebra.EssFiniteType K F]
    (M : CurveModel K F) (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : IsUnit (ℓ : K))

local notation "T" => TateModule ℓ (Pic0 K F)

include M hℓ

/-- If an automorphism acts by a power on the constants, the
weighted inverse action on the Picard Tate module has reciprocal
weights. The statement applies to the original Weil pairings and
does not require a compatible system of torsion bases. -/
theorem exists_reciprocal_pic0_tate_eigenvector
    (g : SemilinearAut K F) (q : ℕ) (hg : ∀ c : K, SemilinearAut.baseAut g c = c ^ q)
    {r s : ℤ_[ℓ]} (hr : r ≠ 0) (hrs : r * s = (q : ℤ_[ℓ]))
    {x : T} (hx : x ≠ 0)
    (he : (q • TateModule.rep ℓ (Pic0 K F) (SemilinearAut K F) g⁻¹) x = r • x) :
    ∃ y : T, y ≠ 0 ∧ (q • TateModule.rep ℓ (Pic0 K F) (SemilinearAut K F) g⁻¹) y =
      s • y := by
  obtain ⟨_, ⟨b⟩, hlift⟩ := M.exists_pic0_tateModule_basis_and_lifts ℓ hℓ
  have : Module.Free ℤ_[ℓ] T := Module.Free.of_basis b
  have : Module.Finite ℤ_[ℓ] T := Module.Finite.of_basis b
  obtain ⟨t, ht, hfin, _⟩ := IsCurveOver.exists_separating_transcendental (K := K) (F := F)
  have hfg : ∃ t : F, Transcendental K t ∧
      FiniteDimensional (IntermediateField.adjoin K ({t} : Set F)) F := ⟨t, ht, hfin⟩
  have : HasPrincipalDivisors K F := IsCurveOver.hasPrincipalDivisors
  let w (n : ℕ) := (Pic0.nonempty_divisorialWeilPairingData_of_isAlgClosed K F hfg
    (ℓ ^ n)).some
  have hw (n : ℕ) : Injective (w n).toHom := by
    apply (w n).toHom_injective_of_isUnit hfg
    rw [Nat.cast_pow]
    exact hℓ.pow n
  exact DivisorialWeilPairingData.exists_reciprocal_tate_eigenvector
    w hw hlift g q hg hr hrs hx he

end AlgebraicCurve.CurveModel

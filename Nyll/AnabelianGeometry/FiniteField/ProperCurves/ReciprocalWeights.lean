/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.AnabelianGeometry.FiniteField.Frobenius.ReciprocalComparison
public import Nyll.JacobianVarieties.WeilPairing.ProperFrobeniusReciprocal

/-! # Reciprocal conjugation characters on the proper geometric kernel -/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.PreGaloisCategory
open AlgebraicGeometry AlgebraicGeometry.FiniteEtale EtaleCohomology
open EtaleFundamentalGroups.Cohomology GaloisCohomology ProCGroups.Abelian KummerTheory

namespace AnabelianGeometry.FiniteField

variable (k K F Ω : Type) [Field k] [Finite k] [Field K] [Field F] [Field Ω]
    [Algebra k K] [IsSepClosure k K] [IsAlgClosed K]
    [Algebra k F] [Algebra F Ω] [Algebra k Ω] [IsScalarTower k F Ω]
    [Algebra K Ω] [IsScalarTower k K Ω] [IsSepClosure F Ω] [IsSepClosed Ω]
    (X : Scheme) [IsIntegral X] [IsNormalIntegral X]
    [CompactSpace X] [QuasiSeparatedSpace X] [X.Over (Spec (.of k))]

local notation "b" => Spec.algebraMap k K
local notation "c" => (X ↘ Spec (CommRingCat.of k))

variable [IsProper (X ↘ Spec (.of k))] [SmoothOfRelativeDimension 1 (X ↘ Spec (.of k))]
    [GeometricallyIntegral (X ↘ Spec (.of k))]
    [ConnectedSpace ↑(Limits.pullback (Spec.algebraMap k K) (X ↘ Spec (.of k)))]
    (j : Spec (.of F) ⟶ X) [IsPreimmersion j] [IsDominant j] [QuasiCompact j]
    (x : Spec (.of Ω) ⟶ Limits.pullback (Spec.algebraMap k K) (X ↘ Spec (.of k)))
    (hX : x ≫ Limits.pullback.snd (Spec.algebraMap k K) (X ↘ Spec (.of k)) =
      Spec.algebraMap F Ω ≫ j)
    (hK : x ≫ Limits.pullback.fst (Spec.algebraMap k K) (X ↘ Spec (.of k)) = Spec.algebraMap K Ω)
    (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : IsUnit (ℓ : k))

local notation "y" => (x ≫ Limits.pullback.snd b c)
local notation "π" => arithmeticFundamentalGroupHom k K c y

include hX hK hℓ

/-- Over finite constants, every eigencharacter on the proper
geometric kernel has a reciprocal character for the cyclotomic
multiplier. Both occur over the original adic field. -/
theorem nontrivial_proper_geometric_reciprocal_of_lift
    {w : π₁ᵉᵗ(y) →* ℚ_[ℓ]ˣ} (hw : Nontrivial (normalCharacterSpace (π).toMonoidHom.ker w)) :
    Nontrivial (normalCharacterSpace (π).toMonoidHom.ker
      ((rationalCyclotomicWeight k K ℓ).comp (π).toMonoidHom / w)) := by
  let : Fintype k := Fintype.ofFinite k
  refine nontrivial_geometric_reciprocal_of_lift k K F Ω X j x hX hK ℓ hℓ hw ?_
  intro _ _ r s hr hrs _ z hz hz'
  exact AlgebraicCurve.exists_reciprocal_proper_h1_eigenvector k K X ℓ hℓ hr hrs hz hz'

end AnabelianGeometry.FiniteField

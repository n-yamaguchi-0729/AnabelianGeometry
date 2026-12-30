/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.GaloisCohomology.ProfiniteIntegers.ReciprocalConjugation
public import Nyll.GaloisCohomology.Kummer.Concrete.RationalCyclotomicWeight
public import Nyll.EtaleFundamentalGroups.Cohomology.FrobeniusKernelCharacters
public import Nyll.GaloisCohomology.Topology.FrobeniusGenerator

/-! # Passing reciprocal Frobenius eigenvalues to arithmetic conjugation -/

public section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.PreGaloisCategory
open AlgebraicGeometry AlgebraicGeometry.FiniteEtale EtaleCohomology EtaleCohomology.Classical
open EtaleFundamentalGroups.Cohomology GaloisCohomology ProCGroups.Abelian KummerTheory

namespace AnabelianGeometry.FiniteField

variable (k K F Ω : Type u) [Field k] [Fintype k] [Field K] [Field F] [Field Ω]
    [Algebra k K] [IsSepClosure k K] [IsAlgClosed K]
    [Algebra k F] [Algebra F Ω] [Algebra k Ω] [IsScalarTower k F Ω]
    [Algebra K Ω] [IsScalarTower k K Ω] [IsSepClosure F Ω] [IsSepClosed Ω]
    (X : Scheme.{u}) [IsIntegral X] [IsNormalIntegral X]
    [CompactSpace X] [QuasiSeparatedSpace X] [X.Over (Spec (.of k))]

local notation "b" => Spec.map (CommRingCat.ofHom (algebraMap k K))
local notation "c" => (X ↘ Spec (CommRingCat.of k))

variable [ConnectedSpace ↑(Limits.pullback (Spec.algebraMap k K) (X ↘ Spec (.of k)))]
    (j : Spec (.of F) ⟶ X) [IsPreimmersion j] [IsDominant j] [QuasiCompact j]
    (x : Spec (.of Ω) ⟶ Limits.pullback (Spec.algebraMap k K) (X ↘ Spec (.of k)))
    (hX : x ≫ Limits.pullback.snd (Spec.algebraMap k K) (X ↘ Spec (.of k)) =
      Spec.algebraMap F Ω ≫ j)
    (hK : x ≫ Limits.pullback.fst (Spec.algebraMap k K) (X ↘ Spec (.of k)) = Spec.algebraMap K Ω)
    (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : IsUnit (ℓ : k))

local notation "y" => (x ≫ Limits.pullback.snd b c)
local notation "π" => arithmeticFundamentalGroupHom k K c y

local notation "V" => rationalEllAdicCohomology ℓ (Limits.pullback c b) 1
local notation "T" => finiteFieldFrobeniusRationalEllAdicCohomology k K X ℓ 1
local notation "A" =>
  MonoidHom.comp (rationalCyclotomicWeight k K ℓ) (ContinuousMonoidHom.toMonoidHom π)

include hX hK hℓ

/-- A reciprocal eigenvalue for geometric H¹ at a lift of Frobenius
produces a reciprocal conjugation character on the same geometric kernel. -/
theorem nontrivial_geometric_reciprocal_of_lift
    {w : π₁ᵉᵗ(y) →* ℚ_[ℓ]ˣ} (hw : Nontrivial (normalCharacterSpace (π).toMonoidHom.ker w))
    (hF : ∀ t, (π) t = FiniteField.frobeniusAlgEquivOfAlgebraic k K →
      ∀ r s : ℤ_[ℓ], r ≠ 0 → r * s = Fintype.card k → (s : ℚ_[ℓ]) = ((A / w) t : ℚ_[ℓ]) →
      ∀ z : V, z ≠ 0 → T z = (r : ℚ_[ℓ]) • z →
        ∃ v : V, v ≠ 0 ∧ T v = (s : ℚ_[ℓ]) • v) :
    Nontrivial (normalCharacterSpace (π).toMonoidHom.ker
      ((rationalCyclotomicWeight k K ℓ).comp (π).toMonoidHom / w)) := by
  let D := (π).toMonoidHom.ker
  have : CompactSpace D :=
    (isClosed_singleton.preimage (π).continuous).isClosedEmbedding_subtypeVal.compactSpace
  have ha : Continuous (fun g ↦ (A g : ℚ_[ℓ])) :=
    (continuous_rationalCyclotomicWeight k K ℓ).comp (π).continuous
  have hD (u : D) : A u = 1 :=
    (congrArg (rationalCyclotomicWeight k K ℓ) u.property).trans (map_one _)
  obtain ⟨t, ht, hT⟩ := exists_arithmeticFrobenius_characterComparison k K F Ω X j x ℓ hX hK
  have hd : Dense (Subgroup.zpowers (π t) : Set Gal(K/k)) := by
    rw [ht]
    exact dense_frobenius_zpowers k K
  have hq : (A t : ℚ_[ℓ]) = Fintype.card k := by
    change (rationalCyclotomicWeight k K ℓ (π t) : ℚ_[ℓ]) = _
    rw [ht]
    exact rationalCyclotomicWeight_frobenius k K ℓ hℓ
  refine nontrivial_normalCharacterSpace_div ℓ (π).toMonoidHom (π).continuous
    A ha hD t hd (Fintype.card k) hq
    (finiteFieldFrobeniusRationalEllAdicCohomology k K X ℓ 1)
    (rationalConstantFieldKernelCharacterEquiv k K X x ℓ) hT (hF t ht) hw

end AnabelianGeometry.FiniteField

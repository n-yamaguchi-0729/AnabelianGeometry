/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.AnabelianGeometry.FiniteField.Frobenius.ReciprocalComparison
public import Nyll.AnabelianGeometry.FiniteField.OpenCurves.ReciprocalEigenvalues
public import Nyll.ProCGroups.Abelian.ProcyclicWeightOrder

/-! # Reciprocal conjugation weights for a curve with boundary -/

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

variable [ConnectedSpace ↑(Limits.pullback (Spec.algebraMap k K) (X ↘ Spec (.of k)))]
    (j : Spec (.of F) ⟶ X) [IsPreimmersion j] [IsDominant j] [QuasiCompact j]
    (x : Spec (.of Ω) ⟶ Limits.pullback (Spec.algebraMap k K) (X ↘ Spec (.of k)))
    (hX : x ≫ Limits.pullback.snd (Spec.algebraMap k K) (X ↘ Spec (.of k)) =
      Spec.algebraMap F Ω ≫ j)
    (hK : x ≫ Limits.pullback.fst (Spec.algebraMap k K) (X ↘ Spec (.of k)) = Spec.algebraMap K Ω)
    (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : IsUnit (ℓ : k))

local notation "y" => (x ≫ Limits.pullback.snd b c)
local notation "π" => arithmeticFundamentalGroupHom k K c y

local notation "A" =>
  MonoidHom.comp (rationalCyclotomicWeight k K ℓ) (ContinuousMonoidHom.toMonoidHom π)

variable [CompactSpace ↑(Limits.pullback (Spec.algebraMap k K) (X ↘ Spec (.of k)))]
    {C : Scheme} [C.Over (Spec (.of k))] [IsProper (C ↘ Spec (.of k))]
    [SmoothOfRelativeDimension 1 (C ↘ Spec (.of k))]
    [GeometricallyIntegral (C ↘ Spec (.of k))]
    (i : X ⟶ C) [IsOpenImmersion i] (hi : i ≫ (C ↘ Spec (.of k)) = X ↘ Spec (.of k))

include hX hK hℓ hi

/-- For an open curve, the cyclotomic reciprocal of each occurring
weight is again a weight whenever it has infinite order. -/
theorem nontrivial_open_geometric_reciprocal_of_lift
    {w : π₁ᵉᵗ(y) →* ℚ_[ℓ]ˣ} (hw : Nontrivial (normalCharacterSpace (π).toMonoidHom.ker w))
    (hn : ¬IsOfFinOrder (A / w)) :
    Nontrivial (normalCharacterSpace (π).toMonoidHom.ker (A / w)) := by
  let : Fintype k := Fintype.ofFinite k
  refine nontrivial_geometric_reciprocal_of_lift k K F Ω X j x hX hK ℓ hℓ hw ?_
  intro t ht r s hr hrs hst z hz hz'
  refine exists_reciprocal_open_h1_eigenvector k K i hi ℓ hℓ hr hrs ?_ hz hz'
  have ha : Continuous (fun g ↦ (A g : ℚ_[ℓ])) :=
    (continuous_rationalCyclotomicWeight k K ℓ).comp (π).continuous
  have hc := continuous_of_nontrivial_normalCharacterSpace hw
  have hd : Continuous (fun g ↦ ((A / w) g : ℚ_[ℓ])) := by
    apply (ha.mul (hc.comp continuous_inv)).congr
    intro g
    change (A g : ℚ_[ℓ]) * (w g⁻¹ : ℚ_[ℓ]) = _
    rw [map_inv, MonoidHom.div_apply, div_eq_mul_inv, Units.val_mul]
  have hk (v : (π).toMonoidHom.ker) : (A / w) v = 1 := by
    have hv : A v = 1 :=
      (congrArg (rationalCyclotomicWeight k K ℓ) v.property).trans (map_one _)
    rw [MonoidHom.div_apply, hv, normalCharacterSpace_le_weight_ker hw v, div_one]
  have ht' : Dense (Subgroup.zpowers (π t) : Set Gal(K/k)) := by
    rw [ht]
    exact dense_frobenius_zpowers k K
  intro n hpos
  rw [hst]
  exact pow_ne_one_of_dense_quotient (π).toMonoidHom (π).continuous
    (A / w) hd hk t ht' hn hpos

end AnabelianGeometry.FiniteField

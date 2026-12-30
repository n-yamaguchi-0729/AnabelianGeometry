/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.JacobianVarieties.WeilPairing.ProperFrobeniusReciprocal
public import Nyll.EtaleCohomology.Frobenius.ScalarPowerEigenvectors
public import Nyll.AnabelianGeometry.FiniteField.Frobenius.ProperH1OpenImmersion

/-! # Reciprocal Frobenius eigenvalues away from the boundary -/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.PreGaloisCategory
open AlgebraicGeometry AlgebraicGeometry.FiniteEtale EtaleCohomology
open AlgebraicGeometry.SmoothProperCurve EtaleCohomology.Classical

namespace AnabelianGeometry.FiniteField

universe v

private theorem lift_reciprocal {L : Type*} [Field L] {D E : Type v}
    [AddCommGroup D] [Module L D] [AddCommGroup E] [Module L E]
    {q r s : L} (A : Module.End L D) (B : Module.End L E) (j : E →ₗ[L] D)
    (h : j.range = LinearMap.scalarPowerCore A q ∧ Function.Injective j ∧ A.comp j = j.comp B)
    (hr : ∀ n : ℕ, 0 < n → r ^ n ≠ q ^ n)
    (hB : ∀ {z : E}, z ≠ 0 → B z = r • z → ∃ w : E, w ≠ 0 ∧ B w = s • w)
    {x : D} (hx : x ≠ 0) (he : A x = r • x) :
    ∃ y : D, y ≠ 0 ∧ A y = s • y := by
  obtain ⟨hcore, hj, hF⟩ := h
  have hA (z) : A (j z) = j (B z) := LinearMap.congr_fun hF z
  obtain ⟨z, hz, hz', _⟩ :=
    LinearMap.exists_eigenvector_of_scalarPowerCore A B j hj hA hcore hr hx he
  obtain ⟨w, hw, hw'⟩ := hB hz hz'
  exact ⟨j w, fun h ↦ hw (hj (h.trans (map_zero j).symm)),
    (hA w).trans ((congrArg j hw').trans (map_smul j s w))⟩

variable (k K : Type) [Field k] [Fintype k] [Field K] [IsAlgClosed K]
    [Algebra k K] [Algebra.IsAlgebraic k K]
    {U C : Scheme} [U.Over (Spec (.of k))] [C.Over (Spec (.of k))]

local notation "b" => specMap k K
local notation "u" => (U ↘ Spec (CommRingCat.of k))
local notation "c" => (C ↘ Spec (CommRingCat.of k))

variable [IsProper (C ↘ Spec (.of k))] [SmoothOfRelativeDimension 1 (C ↘ Spec (.of k))]
    [GeometricallyIntegral (C ↘ Spec (.of k))]
    (i : U ⟶ C) [IsOpenImmersion i] (hi : i ≫ (C ↘ Spec (.of k)) = U ↘ Spec (.of k))
    [ConnectedSpace ↑(pullback (specMap k K) (U ↘ Spec (.of k)))]
    [CompactSpace ↑(pullback (specMap k K) (U ↘ Spec (.of k)))]
    (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : IsUnit (ℓ : k))

local notation "V" => rationalEllAdicCohomology ℓ (pullback u b) 1
local notation "T" => finiteFieldFrobeniusRationalEllAdicCohomology k K U ℓ 1

include hi hℓ

/-- The reciprocal of a Frobenius eigenvalue of open H¹ is an
eigenvalue whenever this reciprocal is not a root of unity. -/
theorem exists_reciprocal_open_h1_eigenvector
    {r s : ℤ_[ℓ]} (hr : r ≠ 0) (hrs : r * s = (Fintype.card k : ℤ_[ℓ]))
    (hs : ∀ n : ℕ, 0 < n → (s : ℚ_[ℓ]) ^ n ≠ 1)
    {x : V} (hx : x ≠ 0) (he : T x = (r : ℚ_[ℓ]) • x) :
    ∃ y : V, y ≠ 0 ∧ T y = (s : ℚ_[ℓ]) • y := by
  let f : pullback u b ⟶ pullback c b :=
    pullback.lift (pullback.fst u b ≫ i) (pullback.snd u b)
      (by rw [Category.assoc, hi, pullback.condition])
  have hf : f ≫ pullback.fst c b = pullback.fst u b ≫ i := pullback.lift_fst _ _ _
  have hg : f ≫ pullback.snd c b = pullback.snd u b := pullback.lift_snd _ _ _
  have hK : IsUnit (ℓ : K) := by
    simpa only [map_natCast] using hℓ.map (algebraMap k K)
  have hpow (n : ℕ) (hn : 0 < n) :
      (r : ℚ_[ℓ]) ^ n ≠ (Fintype.card k : ℚ_[ℓ]) ^ n := by
    have hq : (r : ℚ_[ℓ]) * (s : ℚ_[ℓ]) = Fintype.card k := by
      rw [← PadicInt.coe_mul, hrs, PadicInt.coe_natCast]
    intro h
    apply hs n hn
    apply mul_left_cancel₀ (pow_ne_zero n (show (r : ℚ_[ℓ]) ≠ 0 from
      fun he ↦ hr (PadicInt.ext he)))
    rw [← mul_pow, hq, mul_one, h]
  obtain ⟨p, rfl⟩ : ∃ p : ℕ+, (p : ℕ) = ℓ := ⟨⟨ℓ, (Fact.out : ℓ.Prime).pos⟩, rfl⟩
  exact lift_reciprocal _ _ _
    (properH1_openImmersion_image_and_injective k K i hi f hf hg p hK) hpow
    (AlgebraicCurve.exists_reciprocal_proper_h1_eigenvector k K C p hℓ hr hrs)
    hx he

end AnabelianGeometry.FiniteField

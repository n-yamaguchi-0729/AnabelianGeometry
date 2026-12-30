/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.FiniteLevels
public import Nyll.NeukirchUchida.Horizontal.Criterion
public import Nyll.NeukirchUchida.KummerMap.Radicals

/-!
# A realization criterion with horizontal places and finite power classes

The coefficient identifications and the places may be chosen independently
at every finite level. In the reverse direction the places are obtained by
successively specializing parameters of a transcendence basis.
-/

@[expose] public section

namespace Nyll.NeukirchUchida.Horizontal

open Filter IntermediateField IsLocalRing KummerMap

variable {K L A B : Type*} [Field K] [Field L] [Field A] [Field B]
    [Algebra K A] [Algebra L B] [CharZero K] [CharZero L]
    [IsAlgClosure K A] [IsAlgClosure L B] (φ : Gal(A/K) ≃ₜ* Gal(B/L))
    (H : OpenSubgroup Gal(A/K))

local notation "D" => imageFixedField φ H
local notation "F" => fixedField H.toSubgroup

/-- The maps on finite power classes induced by the Galois group isomorphism
and identifications of the roots of unity. -/
noncomputable def kummerClasses
    (χ : ∀ n : ℕ, [NeZero n] → rootsOfUnity n B ≃* rootsOfUnity n A)
    (hχ : ∀ n : ℕ, [NeZero n] → Equivariant φ H (χ n)) (n : ℕ) (hn : n ≠ 0) :
    Dˣ →* Classes n F := by
  have : NeZero n := ⟨hn⟩
  exact (hχ n).equiv.toMonoidHom.comp (classOf n)

variable [Algebra.EssFiniteType ℚ K]

omit [Algebra.EssFiniteType ℚ K] in
/-- An ambient realization inducing the chosen root maps supplies common
representatives for all exponents at a finite level. -/
theorem class_of_realization (e : B ≃+* A)
    (he : ∀ (g : Gal(A/K)) (x : B), φ g x = e.symm (g (e x)))
    (χ : ∀ n : ℕ, [NeZero n] → rootsOfUnity n B ≃* rootsOfUnity n A)
    (hχ : ∀ n : ℕ, [NeZero n] → Equivariant φ H (χ n))
    (hroot : ∀ n : ℕ, [NeZero n] → ∀ ζ, (χ n ζ).val.val = e ζ.val.val)
    (x : Dˣ) (n : ℕ) (hn : n ≠ 0) :
    kummerClasses φ H χ hχ n hn x =
      classOf n (Units.map (fixedFieldEquiv φ e he H.toSubgroup).toRingHom.toMonoidHom x) := by
  have : NeZero n := ⟨hn⟩
  have : IsAlgClosed B := IsAlgClosure.isAlgClosed L
  obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq ((x : D) : B) (NeZero.pos n)
  apply ((hχ n).equiv_apply_iff x _).mpr
  refine ⟨u, e u, hu, ?_, fun g hg ↦ ?_⟩
  · rw [← map_pow, hu]
    rfl
  have hu₀ : u ≠ 0 := fun h ↦ coe_unit_ne_zero x (by rw [← hu, h, zero_pow hn])
  have hpow : (φ g u / u) ^ n = 1 := by
    rw [div_pow, ← map_pow, hu, (mem_fixedField_iff _ _).mp (x : D).property
      (φ g) ⟨g, hg, rfl⟩, div_self (coe_unit_ne_zero x)]
  refine ⟨rootsOfUnity.mkOfPowEq _ hpow, (div_mul_cancel₀ _ hu₀).symm, ?_⟩
  rw [hroot]
  change g (e u) = e (φ g u / u) * e u
  rw [← map_mul, div_mul_cancel₀ _ hu₀, he, e.apply_symm_apply]

private theorem places_of_realization (e : B ≃+* A)
    (he : ∀ (g : Gal(A/K)) (x : B), φ g x = e.symm (g (e x))) :
    ∃ (χ : ∀ n : ℕ, [NeZero n] → rootsOfUnity n B ≃* rootsOfUnity n A)
      (hχ : ∀ n : ℕ, [NeZero n] → Equivariant φ H (χ n)),
      HasPlaces (kummerClasses φ H χ hχ) := by
  have : FiniteDimensional K F := finiteDimensional_fixedField_of_isOpen _ H.isOpen
  have : Algebra.EssFiniteType ℚ F := Algebra.EssFiniteType.comp ℚ K F
  let χ (n : ℕ) [NeZero n] := e.toMulEquiv.restrictRootsOfUnity n
  have hχ (n : ℕ) [NeZero n] : Equivariant φ H (χ n) := by
    intro g _ ζ
    exact rootsOfUnity.coe_injective (e.eq_symm_apply.mp (he g ζ.val.val))
  refine ⟨χ, hχ, hasPlaces_of_embedding (fixedFieldEquiv φ e he H.toSubgroup).toRingHom ?_⟩
  exact class_of_realization φ H e he χ hχ (fun _ _ _ ↦ rfl)

private theorem unitData_of_places
    (χ : ∀ n : ℕ, [NeZero n] → rootsOfUnity n B ≃* rootsOfUnity n A)
    (hχ : ∀ n : ℕ, [NeZero n] → Equivariant φ H (χ n))
    (hp : HasPlaces (kummerClasses φ H χ hχ)) : UnitData φ H := by
  have : FiniteDimensional K F := finiteDimensional_fixedField_of_isOpen _ H.isOpen
  have : Algebra.EssFiniteType ℚ F := Algebra.EssFiniteType.comp ℚ K F
  obtain ⟨σ, hσ, 𝓕, h𝓕, hint, hr⟩ := hp.units
  let f (P : PlacePair D F) :
      Σ V : ValuationSubring D, Σ W : ValuationSubring F, ResidueField V →+* ResidueField W :=
    ⟨P.V, P.W, P.r⟩
  refine ⟨σ, fun x ↦ (radicalMatch_iff χ hχ x (σ x)).mpr ?_, map f 𝓕,
    inferInstance, fun y ↦ eventually_map.mpr (hint y), fun x ↦ eventually_map.mpr (hr x)⟩
  intro n _
  exact ⟨1, Nat.coprime_one_left _, (pow_one _).trans (hσ x n (NeZero.ne n))⟩

/-- Finite approximations and compatible residue classes at all open subgroups
are necessary and sufficient for unique realization in characteristic zero. -/
theorem realization_iff_kummerPlaces :
    (∃! e : B ≃+* A, ∀ (g : Gal(A/K)) (x : B), φ g x = e.symm (g (e x))) ↔
      ∀ H : OpenSubgroup Gal(A/K),
        ∃ (χ : ∀ n : ℕ, [NeZero n] → rootsOfUnity n B ≃* rootsOfUnity n A)
          (hχ : ∀ n : ℕ, [NeZero n] → Equivariant φ H (χ n)),
          HasPlaces (kummerClasses φ H χ hχ) := by
  constructor
  · exact fun ⟨e, he, _⟩ H ↦ places_of_realization φ H e he
  intro h
  apply (realization_iff_unitData φ).mpr
  intro J
  obtain ⟨χ, hχ, hp⟩ := h J
  exact unitData_of_places φ J χ hχ hp

end Nyll.NeukirchUchida.Horizontal

/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ProCGroups.Abelian.BoundedEigencharacters
public import Nyll.GaloisCohomology.ProfiniteIntegers.PadicEigencharacters

/-! # Reciprocal scalar weights on a procyclic kernel -/

public section

universe u v

open Function
open scoped TensorProduct

namespace ProCGroups.Abelian

attribute [local instance] padicCharacterModule

variable (ℓ : ℕ) [Fact ℓ.Prime]
    {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    {Γ : Type v} [Group Γ] [TopologicalSpace Γ] [T2Space Γ]
    (π : G →* Γ) (hπ : Continuous π) [CompactSpace π.ker]
    (a : G →* ℚ_[ℓ]ˣ) (ha : Continuous (fun g ↦ (a g : ℚ_[ℓ])))
    (haπ : ∀ x : π.ker, a x = 1) (t : G) (ht : Dense (Subgroup.zpowers (π t) : Set Γ))

local notation "W" =>
  TensorProduct ℤ_[ℓ] ℚ_[ℓ] (Additive (π.ker →ₜ* Multiplicative ℤ_[ℓ]))
local notation "C" =>
  ContinuousMonoidHom.ofClass (ProCGroups.Subgroup.conjNormalContinuousMulEquiv π.ker t)

include hπ ha haπ ht in
/-- Reciprocal eigenvalues on a Frobenius module yield reciprocal
conjugation weights on all characters of the procyclic kernel. -/
theorem nontrivial_normalCharacterSpace_div
    (q : ℕ) (hq : (a t : ℚ_[ℓ]) = q)
    {V : Type*} [AddCommGroup V] [Module ℚ_[ℓ] V] (T : V →ₗ[ℚ_[ℓ]] V) (E : V ≃ₗ[ℚ_[ℓ]] W)
    (hE : ∀ z, E (T z) = (padicCharacterPullback ℓ C).baseChange ℚ_[ℓ] (E z))
    {b : G →* ℚ_[ℓ]ˣ}
    (hT : ∀ r s : ℤ_[ℓ], r ≠ 0 → r * s = q → (s : ℚ_[ℓ]) = ((a / b) t : ℚ_[ℓ]) →
      ∀ x : V, x ≠ 0 → T x = (r : ℚ_[ℓ]) • x →
        ∃ y : V, y ≠ 0 ∧ T y = (s : ℚ_[ℓ]) • y)
    (hb : Nontrivial (normalCharacterSpace π.ker b)) :
    Nontrivial (normalCharacterSpace π.ker (a / b)) := by
  have hc := continuous_of_nontrivial_normalCharacterSpace hb
  have hd : Continuous (fun g ↦ ((a / b) g : ℚ_[ℓ])) := by
    apply (ha.mul (hc.comp continuous_inv)).congr
    intro g
    change (a g : ℚ_[ℓ]) * (b g⁻¹ : ℚ_[ℓ]) = _
    rw [map_inv, MonoidHom.div_apply, div_eq_mul_inv, Units.val_mul]
  have hdπ (x : π.ker) : (a / b) x = 1 := by
    rw [MonoidHom.div_apply, haπ x, normalCharacterSpace_le_weight_ker hb x, div_one]
  obtain ⟨z, hz, hz'⟩ := (nontrivial_normalCharacterSpace_iff_padic_eigenvector
    ℓ π hπ b hc (normalCharacterSpace_le_weight_ker hb) t ht).mp hb
  obtain ⟨x, rfl⟩ := E.surjective z
  let r : ℤ_[ℓ] := ⟨(b t : ℚ_[ℓ]), (norm_normalCharacter_weight hb t).le⟩
  have hu : ‖((a / b) t : ℚ_[ℓ])‖ ≤ 1 := by
    rw [MonoidHom.div_apply, div_eq_mul_inv, Units.val_mul, ← map_inv, norm_mul,
      norm_normalCharacter_weight hb, mul_one, hq]
    rw [← PadicInt.coe_natCast]
    exact (q : ℤ_[ℓ]).property
  let s : ℤ_[ℓ] := ⟨((a / b) t : ℚ_[ℓ]), hu⟩
  have hr : r ≠ 0 := fun h ↦ (b t).ne_zero (congrArg Subtype.val h)
  have hrs : r * s = (q : ℤ_[ℓ]) := by
    apply PadicInt.ext
    rw [PadicInt.coe_mul, PadicInt.coe_natCast]
    change (b t : ℚ_[ℓ]) * ((a / b) t : ℚ_[ℓ]) = _
    rw [← Units.val_mul, MonoidHom.div_apply, mul_div_cancel, hq]
  have hx : T x = (r : ℚ_[ℓ]) • x :=
    E.injective ((hE x).trans (hz'.trans (map_smul E (r : ℚ_[ℓ]) x).symm))
  obtain ⟨y, hy, hy'⟩ := hT r s hr hrs rfl x (E.map_ne_zero_iff.mp hz) hx
  apply (nontrivial_normalCharacterSpace_iff_padic_eigenvector ℓ π hπ (a / b)
    hd hdπ t ht).mpr
  exact ⟨E y, E.map_ne_zero_iff.mpr hy,
    (hE y).symm.trans ((congrArg E hy').trans (map_smul E (s : ℚ_[ℓ]) y))⟩

end ProCGroups.Abelian

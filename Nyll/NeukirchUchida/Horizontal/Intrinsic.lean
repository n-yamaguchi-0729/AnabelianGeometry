/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Horizontal.LevelIso
public import Nyll.NeukirchUchida.Horizontal.ArithmeticKernel
public import Nyll.NeukirchUchida.Horizontal.GeometricKernel

/-! # Intrinsic recognition of the geometric absolute Galois group -/

public section

namespace Nyll.NeukirchUchida.Horizontal

open IntermediateField Detection Nyll.NeukirchUchida.Cyclotomic KummerMap

variable {K A L B Ω : Type*} [Field K] [Field A] [Field L] [Field B]
    [Algebra K A] [Algebra L B] [CharZero K] [CharZero L]
    [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω] (i : Ω →+* A) (j : Ω →+* B)
    (φ : Gal(A/K) ≃ₜ* Gal(B/L))

theorem constantsAction_eq_one (g : Gal(A/K)) :
    constantsAction K i g = 1 ↔ ∀ x, g (i x) = i x := by
  rw [AlgEquiv.ext_iff]
  exact forall_congr' fun x ↦ by
    rw [← constantsAction_apply, i.injective.eq_iff]
    rfl

variable [Algebra.EssFiniteType ℚ K] [Algebra.EssFiniteType ℚ L]
    [IsAlgClosure K A] [IsAlgClosure L B]

/-- Pass to a finite level containing the fourth roots on the target.
A nontrivial normal image would survive the passage to this open subgroup. -/
theorem geometric_kernel_le :
    (constantsAction K i).ker ≤ ((constantsAction L j).comp φ.toMulEquiv.toMonoidHom).ker := by
  let U := (rootStabilizer L B 4).comap φ.toMulEquiv.toMonoidHom φ.continuous
  let f := (constantsAction L j).comp φ.toMulEquiv.toMonoidHom
  have ho : IsOpen (Set.range f) := by
    change IsOpen (Set.range (constantsAction L j ∘ φ))
    rw [Set.range_comp, φ.surjective.range_eq, Set.image_univ]
    exact constantsAction_open L j
  apply kernel_of_open_level f ((constantsAction_continuous L j).comp φ.continuous) ho _ U
  intro g hg hu
  let F := fixedField U.toSubgroup
  let E := imageFixedField φ U
  have : FiniteDimensional K F := finiteDimensional_fixedField_of_isOpen _ U.isOpen
  have : FiniteDimensional L E := finiteDimensional_fixedField_of_isOpen _ (target φ U).isOpen
  have : Algebra.EssFiniteType ℚ F := Algebra.EssFiniteType.comp ℚ K F
  have : Algebra.EssFiniteType ℚ E := Algebra.EssFiniteType.comp ℚ L E
  have : IsAlgClosure F A := ⟨IsAlgClosure.isAlgClosed K,
    Algebra.IsAlgebraic.tower_top (K := K) F⟩
  have : IsAlgClosure E B := ⟨IsAlgClosure.isAlgClosed L,
    Algebra.IsAlgebraic.tower_top (K := L) E⟩
  let ψ := levelIso φ U
  have h₄ (h : Gal(B/E)) : Fixes h 4 := by
    obtain ⟨h, rfl⟩ := ψ.surjective h
    intro z hz
    rw [show ψ h z = _ from levelIso_apply φ U h z]
    exact mem_rootStabilizer.mp (show φ (openGroupEquiv U h).val ∈ rootStabilizer L B 4 from
      (openGroupEquiv U h).property) z hz
  obtain ⟨γ, hγ⟩ := (openGroupEquiv U).surjective (⟨g, hu⟩ : U)
  have he : (openGroupEquiv U γ).val = g := congrArg Subtype.val hγ
  have hi : γ ∈ (constantsAction F i).ker := by
    apply (constantsAction_eq_one i γ).mpr
    intro x
    rw [← openGroupEquiv_apply U γ, he]
    exact (constantsAction_eq_one i g).mp hg x
  have hj : constantsAction E j (levelIso φ U γ) = 1 := map_geometric_kernel i j ψ h₄ hi
  apply (constantsAction_eq_one j (φ g)).mpr
  intro x
  rw [← he, ← levelIso_apply]
  exact (constantsAction_eq_one j _).mp hj x

theorem geometric_kernel_iff (g : Gal(A/K)) :
    (∀ x, g (i x) = i x) ↔ ∀ x, φ g (j x) = j x := by
  rw [← constantsAction_eq_one, ← constantsAction_eq_one]
  refine ⟨fun h ↦ geometric_kernel_le i j φ (show g ∈ (constantsAction K i).ker from h), ?_⟩
  intro h
  have he : constantsAction K i (φ.symm (φ g)) = 1 :=
    geometric_kernel_le j i φ.symm (show φ g ∈ (constantsAction L j).ker from h)
  rwa [φ.symm_apply_apply] at he

end Nyll.NeukirchUchida.Horizontal

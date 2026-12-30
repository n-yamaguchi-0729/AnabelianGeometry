/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.ConstantOpen
public import Nyll.NeukirchUchida.Positive.ConstantModel
public import Nyll.NeukirchUchida.Positive.LevelWeights

/-! # The finite model at the level fixing the additional constants -/

public section

namespace Nyll.NeukirchUchida.Positive

open IntermediateField

variable {K A : Type*} [Field K] [Field A] [Algebra K A] [IsAlgClosure K A]
    [Algebra.IsIntegral (perfectClosure K A) A]
    (H : OpenSubgroup Gal(A/perfectClosure K A))
    (M : Type*) [Field M] [Algebra K M] [Algebra M A] [IsScalarTower K M A]
    [Algebra M (fixedField H.toSubgroup)] [IsScalarTower M (fixedField H.toSubgroup) A]
    [IsPurelyInseparable M (fixedField H.toSubgroup)]
    {l : Type*} [Field l] [Finite l] (i : l →+* A)

local notation "F" => fixedField H.toSubgroup
local notation "E" => adjoin M (Set.range i)
local notation "J" => fixedField (OpenSubgroup.toSubgroup (constantOpen H i))

omit [IsPurelyInseparable M (fixedField H.toSubgroup)] [Algebra K M] [IsScalarTower K M A]
    [IsAlgClosure K A] in
private theorem adjoinedConstants_subset : (E : Set A) ⊆ (J : Set A) := by
  intro x hx
  induction hx using adjoin_induction with
  | mem x hx =>
    obtain ⟨z, rfl⟩ := hx
    exact (mem_fixedField_iff _ _).mpr fun g hg ↦ ((mem_constantOpen H i).mp hg).2 z
  | algebraMap x =>
    rw [IsScalarTower.algebraMap_apply M F A]
    exact fixedField_le
      (show (constantOpen H i).toSubgroup ≤ H.toSubgroup from constantOpen_le H i)
      (algebraMap M F x).property
  | add x y _ _ hx hy => exact (J).add_mem hx hy
  | inv x _ hx => exact (J).inv_mem hx
  | mul x y _ _ hx hy => exact (J).mul_mem hx hy

/-- The compositum with the prescribed finite constants is a model of the
corresponding smaller open subgroup. The assertion includes compatibility
of the model embedding with its original inclusion into the closure. -/
theorem constantOpen_model :
    ∃ _ : Algebra E J, IsScalarTower E J A ∧ IsPurelyInseparable E J := by
  let f := (algebraMap E A).codRestrict J fun x ↦ adjoinedConstants_subset H M i x.property
  let _ := f.toAlgebra
  have : IsScalarTower E J A := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : IsAlgClosure M A :=
    ⟨IsAlgClosure.isAlgClosed K, Algebra.IsAlgebraic.tower_top (K := K) M⟩
  have : IsAlgClosure E A :=
    ⟨IsAlgClosure.isAlgClosed K, Algebra.IsAlgebraic.tower_top (K := M) E⟩
  refine ⟨inferInstance, inferInstance, isPurelyInseparable_iff_perfectClosure_eq_top.mpr ?_⟩
  apply top_unique
  intro x _
  have hx : (x : A) ∈ perfectClosure E A := by
    refine (mem_perfection_iff_fixed _).mpr fun s ↦ ?_
    let g := s.restrictScalars M
    have hg := restrict_mem_of_model H g
    have he : (perfectionGalois K A).symm (g.restrictScalars K) ∈ constantOpen H i :=
      (mem_constantOpen H i).mpr ⟨hg, fun y ↦
        s.commutes (adjoinedConstantsMap M i y)⟩
    exact (mem_fixedField_iff _ _).mp x.property _ he
  obtain ⟨n, a, ha⟩ := mem_perfectClosure_iff.mp hx
  refine mem_perfectClosure_iff.mpr ⟨n, a, (algebraMap J A).injective ?_⟩
  rw [← IsScalarTower.algebraMap_apply, map_pow]
  exact ha

end Nyll.NeukirchUchida.Positive

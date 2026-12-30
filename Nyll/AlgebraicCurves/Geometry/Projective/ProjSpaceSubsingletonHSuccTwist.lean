/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.ProjectiveSpace.Cover
public import Nyll.SchemeTheory.Cohomology.Cech.ProjSpaceCechGradedModule
public import Nyll.AlgebraicCurves.Geometry.Projective.ProjTwistDatum
public import Nyll.AlgebraicCurves.Geometry.Projective.ProjSpaceSecShiftTwistGradedModuleEquiv
public import Nyll.AlgebraicCurves.Geometry.Projective.ProjSpaceIsFGHomInjectiveSaturatedTwistGradedModule
public import Nyll.SchemeTheory.Cohomology.Cech.ProjSpaceCechGradedSerreVanishing
public import Nyll.SchemeTheory.HomologicalAlgebra.FiniteDimensionalExactSequences
public import Nyll.SchemeTheory.Cohomology.Cech.ProjSpaceCechTwist

public import Nyll.SchemeTheory.ProjectiveSpace.TwistingSheafCechComparison

/-! # Higher cohomology of sufficiently positive twists -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory ProjSpaceCech

namespace AlgebraicGeometry.ProjSpace

open AlgebraicCurves.Cohomology.Cech.Proofs
open OModulePresheaf_cechFinite_unit_of_isClosedImmersion_proj
open OModulePresheaf_cechFinite_unit_of_isClosedImmersion_proj.AlgebraicGeometry
open ProjSpace.ClosedImmCech
  (idxEquiv altImg_nonempty)

attribute [local instance] MvPolynomial.gradedAlgebra

namespace ShiftCover

variable {A : Type u} [CommRing A] {n : ℕ} {X : Scheme.{u}}
    (f : X ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) A)) [IsAffineHom f]
    (p : X ⟶ Spec (.of A)) (m : ℕ)

local notation "G" => GradedModule.shift (twistGradedModule f p) (m : ℤ)
local notation "F" => twist p f m
local notation "K" => stdCoverPullback f

private theorem intersection (q : ℕ) (s : (K).Idx q) :
    (K).inter s = ⨅ j ∈ Idx.img n (idxEquiv f q s), pullbackChart f j := by
  change (⨅ k, pullbackChart f ((idxEquiv f q s).val k)) =
    ⨅ j ∈ Finset.univ.image (idxEquiv f q s).val, pullbackChart f j
  rw [Finset.iInf_finset_image]
  simp only [Finset.mem_univ, iInf_true]

private def chart (q : ℕ) (s : (K).Idx q) :
    GradedModule.sec G (Idx.img n (idxEquiv f q s)) ≃ₗ[A] (F).obj ((K).inter s) :=
  ((exists_sec_shift_twistGradedModule_equiv f p m).choose _
    (altImg_nonempty _)).trans (restrictionAlongEquality F (intersection f q s).symm)

private def assemble (q : ℕ) : GradedModule.cochain G q ≃ₗ[A] (F).cochain K q :=
  (LinearEquiv.piCongrLeft' A (fun a : Idx n q => GradedModule.sec G (Idx.img n a))
    (idxEquiv f q).symm).trans (LinearEquiv.piCongrRight (chart f p m q))

private theorem onFace (q : ℕ) (s : (K).Idx (q + 1)) (j : Fin (q + 2))
    (z : GradedModule.sec G (Idx.img n (Idx.face n (idxEquiv f (q + 1) s) j))) :
    chart f p m (q + 1) s (GradedModule.faceRes G (idxEquiv f _ s) j z) =
      (F).res (CechCochains.inter_le_omit (K).U s.val j) (chart f p m q ((K).face s j) z) := by
  let h := Idx.img_face_subset n (idxEquiv f _ s) j
  have loc := (exists_sec_shift_twistGradedModule_equiv f p m).choose_spec _ _
    (altImg_nonempty _) h z
  change (F).res (intersection f _ s).le
    ((exists_sec_shift_twistGradedModule_equiv f p m).choose _ (altImg_nonempty _)
      (GradedModule.secIncl G h z)) = _
  rw [loc]
  unfold chart
  erw [LinearEquiv.trans_apply, OModulePresheaf.res_res, OModulePresheaf.res_res]
  · rfl
  · exact (intersection f q ((K).face s j)).le
  · exact le_iInf fun i => le_iInf fun hi => iInf₂_le i (h hi)

private theorem assemble_d (q : ℕ) (z : GradedModule.cochain G q) :
    assemble f p m (q + 1) (GradedModule.d G q z) =
      (F).d K q (assemble f p m q z) := by
  funext s
  change chart f p m _ s (GradedModule.d G q z (idxEquiv f _ s)) = _
  rw [GradedModule.d_apply, map_sum, OModulePresheaf.d_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, show (-1 : A) ^ (j : ℕ) = (((-1 : ℤ) ^ (j : ℕ) : ℤ) : A) by
    simp only [Int.cast_pow, Int.cast_neg, Int.cast_one], Int.cast_smul_eq_zsmul]
  exact congrArg (fun a => ((-1 : ℤ) ^ (j : ℕ)) • a)
    (onFace f p m q s j (z (Idx.face n (idxEquiv f _ s) j)))

private theorem comparison (i : ℕ) :
    Nonempty (GradedModule.H G (i + 1) ≃ₗ[A] (F).HSucc K i) :=
  (LinearMap.nonempty_kerModRange_equiv_of_equiv_comm
    (C := GradedModule.cochain G) (C' := (F).cochain K)
    (GradedModule.d G) ((F).d K) (assemble f p m) (assemble_d f p m)).2 i

end ShiftCover

theorem exists_forall_subsingleton_HSucc_twist
    {A : Type u} [CommRing A] [IsNoetherianRing A] {N : ℕ} {X : Scheme.{u}}
    (φ : X ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) A)) [IsFinite φ]
    (π : X ⟶ Spec (.of A)) (hπ : φ ≫ ProjSpace.π A N = π) :
    ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → ∀ i : ℕ,
      Subsingleton ((ProjSpace.twist π φ m).HSucc (ProjSpace.stdCoverPullback φ) i) := by
  obtain ⟨D, g, finite, mono, sat⟩ :=
    exists_isFG_hom_injective_saturated_twistGradedModule φ π hπ
  obtain ⟨b, kills⟩ := GradedModule.subsingleton_cohomology_shift_of_isFG D finite
  refine ⟨b.toNat, fun m hm i => ?_⟩
  obtain ⟨e⟩ := ShiftCover.comparison φ π m i
  have := kills (m : ℤ) (by omega) (i + 1) (Nat.succ_pos i)
  apply Function.Surjective.subsingleton (f := e ∘ (g.shift m).HMap (i + 1))
  apply e.surjective.comp
  refine ((g.shift m).HMap_bijective_of_saturated mono ?_ (i + 1)).surjective
  intro j d x hx
  obtain ⟨r, y, hy, eq⟩ := sat j (d + m) x hx
  exact ⟨r, y, (show y ∈ D.grade (d + r + m) by rw [add_right_comm]; exact hy), eq⟩

end AlgebraicGeometry.ProjSpace
end

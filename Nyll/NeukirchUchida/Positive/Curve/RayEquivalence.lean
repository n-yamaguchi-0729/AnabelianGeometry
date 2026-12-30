/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.Curve.ArtinImages
public import Nyll.NeukirchUchida.Positive.Curve.PlacesEquiv
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.RayClass.LocalRayWildIntrinsic
public import Nyll.ProCGroups.Topologies.ContinuousQuotientEquiv

/-! # Absolute isomorphisms and reduced ray quotients -/

@[expose] public section

noncomputable section

namespace Nyll.NeukirchUchida.Positive

open AlgebraicCurve LocalClassFieldTheory FunctionField FunctionField.RayClass

variable {K L A B : Type*} [Field K] [Field L] [Field A] [Field B]
    [Algebra K A] [Algebra L B] [IsAlgClosure K A] [IsAlgClosure L B]
    (k l : Type*) [Field k] [Field l] [Finite k] [Finite l]
    [Algebra k K] [Algebra l L] [Algebra (RatFunc k) K] [Algebra (RatFunc l) L]
    [IsScalarTower k (RatFunc k) K] [IsScalarTower l (RatFunc l) L]
    [FunctionField k K] [FunctionField l L]
    [HasPrincipalDivisors k K] [HasPrincipalDivisors l L]
    (φ : Gal(A/K) ≃ₜ* Gal(B/L))

/-- The induced equivalence transports the Artin images of ordinary
units and of principal units at every place. -/
theorem curveAbelianEquiv_units (v : Place k K) (i : ℕ) (hi : i ≤ 1) :
    (placeArtinUnitImage v i).map (curveAbelianEquiv φ).toMulEquiv.toMonoidHom =
      placeArtinUnitImage (placeEquiv k l φ v) i := by
  have hzero : (placeArtinUnitImage v 0).map (curveAbelianEquiv φ).toMulEquiv.toMonoidHom =
      placeArtinUnitImage (placeEquiv k l φ v) 0 := by
    obtain ⟨u, hu⟩ := curveAbove (A := A) k v
    have hw := placeEquiv_restrict k l φ v u hu
    rw [← (curveArtinImages v _ hu).1, ← (curveArtinImages _ _ hw).1]
    apply Subgroup.ext
    intro x
    constructor
    · rintro ⟨a, ⟨g, hg, rfl⟩, rfl⟩
      exact ⟨φ g, (curveEquiv_inertia k l φ u g).mp hg, (curveAbelianEquiv_apply φ g).symm⟩
    · rintro ⟨s, hs, rfl⟩
      obtain ⟨g, rfl⟩ := φ.surjective s
      exact ⟨_, ⟨g, (curveEquiv_inertia k l φ u g).mpr hs, rfl⟩, curveAbelianEquiv_apply φ g⟩
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
  · exact hzero
  obtain ⟨p, hp, hK, hL⟩ := curve_characteristic k l φ
  have : CharP k p := (algebraMap k K).charP (algebraMap k K).injective p
  have : CharP l p := (algebraMap l L).charP (algebraMap l L).injective p
  exact placeArtinUnitImage_one_map_eq_of_zero_map_eq v (placeEquiv k l φ v)
    (curveAbelianEquiv φ).toContinuousMonoidHom ((ringChar.eq k p).trans (ringChar.eq l p).symm)
    hzero

variable (m : AlgebraicCurve.Modulus k K) (n : AlgebraicCurve.Modulus l L)
    (hm : ∀ v, m v ≤ 1) (hn : ∀ v, n (placeEquiv k l φ v) = m v)

include hm hn in
/-- Every reduced ray subgroup corresponds under abelianization. -/
theorem curveAbelianEquiv_ray :
    (artinRaySubgroup m).map (curveAbelianEquiv φ).toMulEquiv.toMonoidHom =
      artinRaySubgroup n := by
  let e := (curveAbelianEquiv φ).toMulEquiv.toMonoidHom
  apply le_antisymm
  · rw [Subgroup.map_le_iff_le_comap]
    refine (artinRaySubgroup_le_closed_iff m _ ((isClosed_artinRaySubgroup n).preimage
      (curveAbelianEquiv φ).continuous_toFun)).mpr fun v ↦ ?_
    rw [← Subgroup.map_le_iff_le_comap, curveAbelianEquiv_units k l φ v _ (hm v), ← hn v]
    exact placeArtinUnitImage_le_artinRaySubgroup n _
  · have hc : IsClosed ((artinRaySubgroup m).map e : Set (localAbsoluteAbelianProfinite L)) := by
      rw [Subgroup.coe_map]
      have he : Continuous e := (curveAbelianEquiv φ).continuous_toFun
      exact ((isClosed_artinRaySubgroup m).isCompact.image he).isClosed
    refine (artinRaySubgroup_le_closed_iff n ((artinRaySubgroup m).map e) hc).mpr fun w ↦ ?_
    obtain ⟨v, rfl⟩ := (placeEquiv k l φ).surjective w
    rw [hn v, ← curveAbelianEquiv_units k l φ v _ (hm v)]
    exact Subgroup.map_mono (placeArtinUnitImage_le_artinRaySubgroup m v)

/-- The induced topological isomorphism at a reduced modulus. -/
def curveRayEquiv :
    (localAbsoluteAbelianProfinite K ⧸ artinRaySubgroup m) ≃ₜ*
      (localAbsoluteAbelianProfinite L ⧸ artinRaySubgroup n) :=
  ProCGroups.QuotientGroup.congrₜ _ _ (curveAbelianEquiv φ)
    (curveAbelianEquiv_ray k l φ m n hm hn)

local notation "γ" => curveRayEquiv k l φ m n hm hn

/-- The projection from the absolute group intertwines the two isomorphisms. -/
theorem curveRayEquiv_apply (g : Gal(A/K)) :
    γ (QuotientGroup.mk' (artinRaySubgroup m) (curveAbelianMap K A g)) =
      QuotientGroup.mk' (artinRaySubgroup n) (curveAbelianMap L B (φ g)) :=
  congrArg (QuotientGroup.mk' (artinRaySubgroup n)) (curveAbelianEquiv_apply φ g)

/-- Closed local Artin images correspond under the induced isomorphism. -/
theorem curveRayEquiv_local (v : Place k K) (x) :
    x ∈ (localRayAbsoluteArtin m v).range.topologicalClosure ↔
      γ x ∈ (localRayAbsoluteArtin n (placeEquiv k l φ v)).range.topologicalClosure := by
  obtain ⟨u, hu⟩ := curveAbove (A := A) k v
  have hw := placeEquiv_restrict k l φ v u hu
  have hd := (curveEquiv_eq_iff k l φ u _).mp rfl
  rw [← (curveArtinImages v _ hu).2 m, ← (curveArtinImages _ _ hw).2 n]
  constructor
  · rintro ⟨a, ⟨g, hg, rfl⟩, rfl⟩
    exact ⟨_, ⟨φ g, (hd g).mp hg, rfl⟩, (curveRayEquiv_apply k l φ m n hm hn g).symm⟩
  · rintro ⟨a, ⟨s, hs, rfl⟩, he⟩
    obtain ⟨g, rfl⟩ := φ.surjective s
    exact ⟨_, ⟨g, (hd g).mpr hs, rfl⟩, (γ).injective
      ((curveRayEquiv_apply k l φ m n hm hn g).trans he)⟩

end Nyll.NeukirchUchida.Positive

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.GaloisCovers.OpenNormalPullbackModel
public import Nyll.EtaleFundamentalGroups.GeometricFiber.EquivariantFiberCoverIso

/-! # The full pointed pullback for a surjective finite quotient -/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.PreGaloisCategory
open ProCGroups ProCGroups.ProC

namespace AlgebraicGeometry.FiniteEtale

universe u v

private def subgroupEquivOfEq
    {G : Type u} [Group G] [TopologicalSpace G] {S T : Subgroup G} (e : S = T) :
    S ≃ₜ* T where
  toMulEquiv := MulEquiv.subgroupCongr e
  continuous_toFun := continuous_subtypeVal.subtype_mk _
  continuous_invFun := continuous_subtypeVal.subtype_mk _

/-- If the finite quotient already surjects on the source fundamental
group, its prescribed pointed target cover pulls back as a whole. The
commuting group model is available with that actual target cover. -/
theorem exists_openNormalPullbackModel_of_surjective_quotient
    {X Y : Scheme.{u}} [ConnectedSpace X] [ConnectedSpace Y]
    {Ω : Type u} [Field Ω] [IsSepClosed Ω] (f : X ⟶ Y) (x : Spec (.of Ω) ⟶ X)
    {D : Type v} [Group D] [TopologicalSpace D] [DiscreteTopology D]
    (q : π₁ᵉᵗ(x ≫ f) →ₜ* D)
    (hq : Function.Surjective (q.comp (fundamentalGroupHom f x)))
    (A : FiniteEtale Y) (hA : IsGalois A) (w : (fiber (x ≫ f)).obj A)
    (hw : MulAction.stabilizer π₁ᵉᵗ(x ≫ f) w = q.ker) :
    ∃ M : OpenNormalPullbackModel f x (OpenNormalSubgroup.ker q),
      M.targetCover = A ∧ IsIso M.inclusion := by
  let s := fundamentalGroupHom f x
  let F := fiber x
  let A' := (pullback f).obj A
  let z := transportedPointOfCompIso (pullback f) (pullbackFiberIso f x) A w
  let e := pointedPullbackFiberEquiv f x (x ≫ f) rfl A
  have he : e z = w := e.apply_symm_apply w
  let : IsGalois A := hA
  let : MulAction.IsPretransitive π₁ᵉᵗ(x) (F.obj A') :=
    (MulAction.isPretransitive_iff_base z).mpr (by
      intro v
      obtain ⟨t, ht⟩ := MulAction.exists_smul_eq π₁ᵉᵗ(x ≫ f) w (e v)
      obtain ⟨g, hg⟩ := hq (q t)
      have hqg : q (s g) = q t := hg
      have hg' : (s g)⁻¹ * t ∈ MulAction.stabilizer π₁ᵉᵗ(x ≫ f) w := by
        rw [hw]
        change q ((s g)⁻¹ * t) = 1
        rw [map_mul, map_inv, hqg, inv_mul_cancel]
      have hg'' : ((s g)⁻¹ * t) • w = w := hg'
      refine ⟨g, e.injective ?_⟩
      calc
        e (g • z) = s g • e z := pointedPullbackFiberEquiv_smul f x (x ≫ f) rfl A g z
        _ = s g • w := congrArg (fun v => s g • v) he
        _ = s g • (((s g)⁻¹ * t) • w) := congrArg (fun v => s g • v) hg''.symm
        _ = t • w := by rw [← mul_smul, mul_inv_cancel_left]
        _ = e v := ht)
  let : Nonempty (F.obj A') := ⟨z⟩
  let : IsConnected A' := FiberFunctor.isConnected_of_isPretransitive F A'
  have hs : MulAction.stabilizer π₁ᵉᵗ(x) z =
      (MulAction.stabilizer π₁ᵉᵗ(x ≫ f) w).comap s.toMonoidHom :=
    stabilizer_transportedPointOfCompIso (pullback f) (pullbackFiberIso f x) A w
  have hA' : IsGalois A' := isGalois_of_stabilizer_normal F A' z (by
    rw [hs, hw]
    infer_instance)
  have hz : F.map (𝟙 A') z = z := by rw [F.map_id]; rfl
  obtain ⟨v, t, hcomm⟩ := exists_fundamentalGroup_square_of_galoisPullbackComponent
    f x A hA w A' (𝟙 A') z hz inferInstance
  let U := OpenNormalSubgroup.ker q
  have hU : MulAction.stabilizer π₁ᵉᵗ(x ≫ f) w = (U : Subgroup π₁ᵉᵗ(x ≫ f)) := hw
  have hV : (MulAction.stabilizer π₁ᵉᵗ(x ≫ f) w).comap s.toMonoidHom =
      (OpenNormalSubgroup.comap s.toMonoidHom s.continuous_toFun U : Subgroup π₁ᵉᵗ(x)) :=
    congrArg (fun H : Subgroup π₁ᵉᵗ(x ≫ f) => H.comap s.toMonoidHom) hU
  let M : OpenNormalPullbackModel f x U :=
    { targetCover := A
      targetPoint := w
      sourceCover := A'
      inclusion := 𝟙 A'
      sourcePoint := z
      targetIsGalois := hA
      sourceIsGalois := hA'
      inclusionMono := inferInstance
      sourceEquiv := v.trans (subgroupEquivOfEq hV)
      targetEquiv := t.trans (subgroupEquivOfEq hU)
      commutes := by
        intro g
        apply Subtype.ext
        exact congrArg
          (fun v : MulAction.stabilizer π₁ᵉᵗ(x ≫ f) w => (v : π₁ᵉᵗ(x ≫ f)))
          (hcomm g) }
  exact ⟨M, rfl, inferInstanceAs (IsIso (𝟙 A'))⟩

end AlgebraicGeometry.FiniteEtale

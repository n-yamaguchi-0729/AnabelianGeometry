/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.GeometricFiber.MatchedAbelianCoverGeometry
public import Nyll.EtaleFundamentalGroups.GeometricFiber.GeometricKernelNaturality
public import Nyll.EtaleFundamentalGroups.GaloisCategories.ConnectedActions
public import Nyll.EtaleFundamentalGroups.FiniteEtale.Connected
public import Nyll.EtaleFundamentalGroups.GeometricFiber.MatchedFiberArithmeticCoverTransport

/-! # Geometric connectedness of the actual selected open covers -/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.PreGaloisCategory
open scoped FintypeCatDiscrete

namespace AlgebraicGeometry.FiniteEtale

universe u

/-- A specified separably closed point lifts to the actual separable
constant extension. Its projection is the original point. -/
theorem exists_geometricPoint_lift_constant
    (k κ : Type u) [Field k] [Field κ] [Algebra k κ] [IsSepClosure k κ]
    {X : Scheme.{u}} (f : X ⟶ Spec (.of k))
    {Ω : Type u} [Field Ω] [IsSepClosed Ω] (x : Spec (.of Ω) ⟶ X) :
    ∃ y : Spec (.of Ω) ⟶ Limits.pullback (Spec.algebraMap k κ) f,
      y ≫ Limits.pullback.snd (Spec.algebraMap k κ) f = x := by
  let b := Spec.preimage (x ≫ f)
  let : Algebra k Ω := b.hom.toAlgebra
  let i : κ →ₐ[k] Ω := IsSepClosed.lift
  let z : Spec (.of Ω) ⟶ Spec (.of κ) := Spec.map (CommRingCat.ofHom i.toRingHom)
  have hz : z ≫ Spec.algebraMap k κ = x ≫ f := by
    rw [← Spec.map_preimage (x ≫ f)]
    change Spec.map (CommRingCat.ofHom i.toRingHom) ≫
      Spec.map (CommRingCat.ofHom (algebraMap k κ)) = Spec.map b
    rw [← Spec.map_comp]
    congr 1
    apply CommRingCat.hom_ext
    ext a
    exact i.commutes a
  exact ⟨Limits.pullback.lift z x hz, Limits.pullback.lift_snd _ _ _⟩

variable (k κ : Type u) [Field k] [Field κ] [Algebra k κ] [IsSepClosure k κ]
  {X : Scheme.{u}} [ConnectedSpace X] [CompactSpace X] [QuasiSeparatedSpace X]
  (f : X ⟶ Spec (.of k))
  [ConnectedSpace (↑(Limits.pullback (Spec.algebraMap k κ) f) : Type u)]
  {Ω : Type u} [Field Ω] [IsSepClosed Ω]
  (y : Spec (.of Ω) ⟶ Limits.pullback (Spec.algebraMap k κ) f)

local notation "a" => Limits.pullback.snd (Spec.algebraMap k κ) f
local notation "x" => y ≫ a
local notation "π" => arithmeticFundamentalGroupHom k κ f x

/-- A connected finite étale cover whose pointed stabilizer has full arithmetic
image stays connected over the algebraic closure, on the same geometric fibre. -/
theorem connectedSpace_pullback_of_stabilizer_arithmetic_range
    (W : FiniteEtale X) [IsConnected W] (w : (fiber x).obj W)
    (hw : (MulAction.stabilizer (π₁ᵉᵗ(x)) w).map (ContinuousMonoidHom.toMonoidHom π) =
      (ContinuousMonoidHom.toMonoidHom π).range) :
    ConnectedSpace ((pullback a).obj W).left := by
  let G := π₁ᵉᵗ(x)
  let K := (ContinuousMonoidHom.toMonoidHom π).ker
  let : MulAction.IsPretransitive G ((fiber x).obj W) :=
    FiberFunctor.isPretransitive_of_isConnected (fiber x) W
  let : MulAction.IsPretransitive K ((fiber x).obj W) :=
    MulAction.isPretransitive_ker_of_stabilizer_map (ContinuousMonoidHom.toMonoidHom π) w hw
  let J := (pullback a).obj W
  let E := geometricFundamentalGroupKernelEquiv k κ X f y
  let t := pullbackFiberIso a y
  let e := t.app W
  let : Nonempty ((fiber y).obj J) := ⟨e.inv w⟩
  let : MulAction.IsPretransitive (π₁ᵉᵗ(y)) ((fiber y).obj J) := by
    constructor
    intro z z'
    obtain ⟨b, hb⟩ := MulAction.exists_smul_eq K (e.hom z) (e.hom z')
    obtain ⟨g, hg⟩ := E.surjective b
    refine ⟨g, (ConcreteCategory.bijective_of_isIso e.hom).injective ?_⟩
    let s := (functorToContActionCompIso (pullback a) t).app W
    have h := ConcreteCategory.congr_hom (s.hom.hom.comm g) z
    change e.hom (g • z) = fundamentalGroupHom a y g • e.hom z at h
    have hcoe : fundamentalGroupHom a y g = b.val :=
      (geometricFundamentalGroupKernelEquiv_apply k κ X f y g).symm.trans
        (congrArg Subtype.val hg)
    exact h.trans (hcoe.symm ▸ hb)
  let : IsConnected J := FiberFunctor.isConnected_of_isPretransitive (fiber y) J
  exact connectedSpace_left_of_isConnected J

/-- Surjectivity of the intrinsic arithmetic projection detects connectedness
of the actual algebraically closed fibre of the same pointed cover. -/
theorem connectedSpace_pullback_of_cover_arithmetic_surjective
    (W : FiniteEtale X) [IsConnected W] (z : Spec (.of Ω) ⟶ W.left) (hz : z ≫ W.hom = x)
    (hsurj : Function.Surjective (arithmeticFundamentalGroupHom k κ (W.hom ≫ f) z)) :
    ConnectedSpace ((pullback a).obj W).left := by
  let w := (fiberObjEquivHom x W).symm (Over.homMk z hz)
  apply connectedSpace_pullback_of_stabilizer_arithmetic_range k κ f y W w
  apply le_antisymm (Subgroup.map_le_range _ _)
  intro s _
  obtain ⟨b, hb⟩ := hsurj s
  let g := pointedFundamentalGroupHom W.hom z x hz b
  have hg : g ∈ MulAction.stabilizer (π₁ᵉᵗ(x)) w := by
    rw [← pointedFundamentalGroupHom_range_eq_stabilizer W z x hz]
    exact ⟨b, rfl⟩
  exact ⟨g, hg, (arithmeticFundamentalGroupHom_pointed_comp k κ W.hom f z x hz b).trans hb⟩

/-- The same connected geometric cover viewed as the literal base change
of its own structure map to the algebraic closure. -/
theorem connectedSpace_cover_over_algebraicClosure
    (W : FiniteEtale X) [IsConnected W] (z : Spec (.of Ω) ⟶ W.left) (hz : z ≫ W.hom = x)
    (hsurj : Function.Surjective (arithmeticFundamentalGroupHom k κ (W.hom ≫ f) z)) :
    ConnectedSpace ↑(Limits.pullback (Spec.algebraMap k κ) (W.hom ≫ f)) := by
  let φ := Spec.algebraMap k κ
  let : ConnectedSpace ((pullback a).obj W).left :=
    connectedSpace_pullback_of_cover_arithmetic_surjective k κ f y W z hz hsurj
  let I : ((pullback a).obj W).left ≅ Limits.pullback a W.hom :=
    Limits.pullbackSymmetry W.hom a
  let : ConnectedSpace ↑(Limits.pullback a W.hom) :=
    I.hom.homeomorph.surjective.connectedSpace I.hom.continuous
  let e := ((IsPullback.of_hasPullback a W.hom).paste_horiz
    (IsPullback.of_hasPullback φ f)).isoPullback
  exact e.hom.homeomorph.surjective.connectedSpace e.hom.continuous

end AlgebraicGeometry.FiniteEtale

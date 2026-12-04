/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.GeometricFiber.PullbackFiberPoint
public import Nyll.EtaleFundamentalGroups.GeometricFiber.CanonicalPointedMaps

/-!
# Pointed endomorphisms of actual connected covers

A scheme map and a commuting map of finite étale covers give the canonical
map of geometric fibers. It intertwines the original fundamental-group
maps. If the pointed fundamental-group map is the identity and one lifted
point is fixed, transitivity fixes every lift in that same connected cover.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.PreGaloisCategory

namespace AlgebraicGeometry.FiniteEtale

universe u

attribute [local instance] finiteEtaleOverCategory
  finiteEtaleHasPullbacksAlong finiteEtaleIsStableUnderBaseChangeAlong

variable {X Y : Scheme.{u}} {Ω : Type u} [Field Ω] [IsSepClosed Ω]

/-- The actual map of geometric fibers from a commuting square of covers,
using the canonical pullback-fiber comparison. -/
noncomputable def fiberSquareMap (f : X ⟶ Y) (x : Spec (.of Ω) ⟶ X)
    (V : FiniteEtale X) (W : FiniteEtale Y)
    (v : V.left ⟶ W.left) (hv : v ≫ W.hom = V.hom ≫ f) :
    (fiber x).obj V → (fiber (x ≫ f)).obj W :=
  fun z => (pullbackFiberIso f x).hom.app W
    ((fiber x).map (MorphismProperty.Over.homMk
      (Limits.pullback.lift v V.hom hv) (Limits.pullback.lift_snd _ _ _)) z)

/-- The original scheme morphism is retained by the fiber-square map. -/
theorem fiberSquareMap_left (f : X ⟶ Y) (x : Spec (.of Ω) ⟶ X)
    (V : FiniteEtale X) (W : FiniteEtale Y)
    (v : V.left ⟶ W.left) (hv : v ≫ W.hom = V.hom ≫ f)
    (z : (fiber x).obj V) :
    (fiberObjEquivHom (x ≫ f) W (fiberSquareMap f x V W v hv z)).left =
      (fiberObjEquivHom x V z).left ≫ v := by
  let l : V ⟶ (pullback f).obj W := MorphismProperty.Over.homMk
    (Limits.pullback.lift v V.hom hv) (Limits.pullback.lift_snd _ _ _)
  change (fiberObjEquivHom (x ≫ f) W
    ((pullbackFiberIso f x).hom.app W ((fiber x).map l z))).left = _
  rw [pullbackFiberIso_hom_fiberObjEquivHom_left]
  have hn := congrArg (fun q : Over.mk x ⟶ ((pullback f).obj W).toComma => q.left)
    (fiberObjEquivHom_naturality x l z)
  rw [← hn]
  change ((fiberObjEquivHom x V z).left ≫ Limits.pullback.lift v V.hom hv) ≫
    Limits.pullback.fst W.hom f = (fiberObjEquivHom x V z).left ≫ v
  rw [Category.assoc, Limits.pullback.lift_fst]

omit [IsSepClosed Ω] in
/-- Fiber-square maps intertwine actual monodromy with the actual induced
fundamental-group homomorphism. -/
theorem fiberSquareMap_smul (f : X ⟶ Y) (x : Spec (.of Ω) ⟶ X)
    (V : FiniteEtale X) (W : FiniteEtale Y)
    (v : V.left ⟶ W.left) (hv : v ≫ W.hom = V.hom ≫ f)
    (γ : π₁ᵉᵗ(x)) (z : (fiber x).obj V) :
    fiberSquareMap f x V W v hv (γ • z) =
      fundamentalGroupHom f x γ • fiberSquareMap f x V W v hv z := by
  let l : V ⟶ (pullback f).obj W := MorphismProperty.Over.homMk
    (Limits.pullback.lift v V.hom hv) (Limits.pullback.lift_snd _ _ _)
  change (pullbackFiberIso f x).hom.app W ((fiber x).map l (γ • z)) = _
  rw [← mulAction_naturality]
  exact pullbackFiberIso_hom_fundamentalGroupHom_apply f x γ W ((fiber x).map l z)

/-- Specify an equal target basepoint for the same actual fiber-square map. -/
noncomputable def pointedFiberSquareMap (f : X ⟶ Y)
    (x : Spec (.of Ω) ⟶ X) (y : Spec (.of Ω) ⟶ Y) (h : x ≫ f = y)
    (V : FiniteEtale X) (W : FiniteEtale Y)
    (v : V.left ⟶ W.left) (hv : v ≫ W.hom = V.hom ≫ f) :
    (fiber x).obj V → (fiber y).obj W := h ▸ fiberSquareMap f x V W v hv

/-- Transport to an equal basepoint retains the original map of schemes. -/
theorem pointedFiberSquareMap_left (f : X ⟶ Y)
    (x : Spec (.of Ω) ⟶ X) (y : Spec (.of Ω) ⟶ Y) (h : x ≫ f = y)
    (V : FiniteEtale X) (W : FiniteEtale Y)
    (v : V.left ⟶ W.left) (hv : v ≫ W.hom = V.hom ≫ f)
    (z : (fiber x).obj V) :
    (fiberObjEquivHom y W (pointedFiberSquareMap f x y h V W v hv z)).left =
      (fiberObjEquivHom x V z).left ≫ v := by
  subst y
  exact fiberSquareMap_left f x V W v hv z

omit [IsSepClosed Ω] in
/-- Transport to an equal basepoint retains canonical monodromy equivariance. -/
theorem pointedFiberSquareMap_smul (f : X ⟶ Y)
    (x : Spec (.of Ω) ⟶ X) (y : Spec (.of Ω) ⟶ Y) (h : x ≫ f = y)
    (V : FiniteEtale X) (W : FiniteEtale Y)
    (v : V.left ⟶ W.left) (hv : v ≫ W.hom = V.hom ≫ f)
    (γ : π₁ᵉᵗ(x)) (z : (fiber x).obj V) :
    pointedFiberSquareMap f x y h V W v hv (γ • z) =
      pointedFundamentalGroupHom f x y h γ • pointedFiberSquareMap f x y h V W v hv z := by
  subst y
  exact fiberSquareMap_smul f x V W v hv γ z

/-- Trivial pointed action on the original fundamental group, together with
one fixed lift, fixes all geometric lifts in the same connected cover. -/
theorem coverMap_fixes_all_lifts_of_pointedFundamentalGroupHom_eq_id
    [ConnectedSpace X] (f : X ⟶ X) (x : Spec (.of Ω) ⟶ X) (h : x ≫ f = x)
    (hπ : pointedFundamentalGroupHom f x x h = ContinuousMonoidHom.id π₁ᵉᵗ(x))
    (W : FiniteEtale X) [IsConnected W]
    (v : W.left ⟶ W.left) (hv : v ≫ W.hom = W.hom ≫ f)
    (z₀ : Spec (.of Ω) ⟶ W.left) (hz₀ : z₀ ≫ W.hom = x) (hfix : z₀ ≫ v = z₀)
    (z : Spec (.of Ω) ⟶ W.left) (hz : z ≫ W.hom = x) : z ≫ v = z := by
  let a₀ : (fiber x).obj W := (fiberObjEquivHom x W).symm (Over.homMk z₀ hz₀)
  let a : (fiber x).obj W := (fiberObjEquivHom x W).symm (Over.homMk z hz)
  let m := pointedFiberSquareMap f x x h W W v hv
  have ha₀ : (fiberObjEquivHom x W a₀).left = z₀ :=
    congrArg (fun q : Over.mk x ⟶ W.toComma => q.left)
      ((fiberObjEquivHom x W).apply_symm_apply (Over.homMk z₀ hz₀))
  have hm₀ : m a₀ = a₀ := by
    apply (fiberObjEquivHom x W).injective
    apply Over.OverMorphism.ext
    calc
      (fiberObjEquivHom x W (m a₀)).left = (fiberObjEquivHom x W a₀).left ≫ v :=
        pointedFiberSquareMap_left f x x h W W v hv a₀
      _ = z₀ ≫ v := congrArg (· ≫ v) ha₀
      _ = z₀ := hfix
      _ = (fiberObjEquivHom x W a₀).left := ha₀.symm
  obtain ⟨γ, hγ⟩ := MulAction.exists_smul_eq π₁ᵉᵗ(x) a₀ a
  have hma : m a = a := by
    have hmγ : m (γ • a₀) = pointedFundamentalGroupHom f x x h γ • m a₀ :=
      pointedFiberSquareMap_smul f x x h W W v hv γ a₀
    rw [hπ, hm₀] at hmγ
    exact (congrArg m hγ.symm).trans (hmγ.trans hγ)
  have ha : (fiberObjEquivHom x W a).left = z :=
    congrArg (fun q : Over.mk x ⟶ W.toComma => q.left)
      ((fiberObjEquivHom x W).apply_symm_apply (Over.homMk z hz))
  have hleft : (fiberObjEquivHom x W (m a)).left =
      (fiberObjEquivHom x W a).left ≫ v :=
    pointedFiberSquareMap_left f x x h W W v hv a
  rw [hma, ha] at hleft
  exact hleft.symm

end AlgebraicGeometry.FiniteEtale

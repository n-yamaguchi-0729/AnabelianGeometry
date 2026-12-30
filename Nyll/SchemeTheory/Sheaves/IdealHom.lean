/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.IdealSheaf.Basic
public import Mathlib.Algebra.Module.Pi
import StacksFrontier.AlgebraicGeometry.Scheme.QuasiCoherent.BasicOpenUnionSections

/-! # Maps of ideals on affine charts

Compatible families form an additive subgroup of the product of the local
linear map spaces. Global scalars act through the restriction on each
factor. The image commutes with restriction to every smaller affine open,
by induction on the span of the restricted generators.
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme.IdealSheafData

variable {X : Scheme.{u}}

/-- A single restriction map for arbitrary opens, including the global chart. -/
def restrictRing {U V : X.Opens} (h : V ≤ U) : Γ(X, U) →+* Γ(X, V) :=
  (X.presheaf.map (homOfLE h).op).hom

/-- Restriction of functions between affine opens. -/
def sres {U V : X.affineOpens} (h : V ≤ U) : Γ(X, U) →+* Γ(X, V) :=
  restrictRing (X := X) (show V.val ≤ U.val from h)

/-- Restriction of global functions to an affine open. -/
def sresTop (U : X.affineOpens) : Γ(X, ⊤) →+* Γ(X, U) :=
  restrictRing (X := X) (le_top : U.val ≤ ⊤)

private theorem tower {U V W : X.Opens} (h : W ≤ V) (k : V ≤ U) :
    (restrictRing h).comp (restrictRing k) = restrictRing (h.trans k) := by
  exact RingHom.ext (Stacks.AlgebraicGeometry.BasicOpenUnion.resO_resO (X := X) k h)

@[simp] lemma sres_sresTop {U V : X.affineOpens} (h : V ≤ U) (s : Γ(X, ⊤)) :
    sres h (sresTop U s) = sresTop V s :=
  DFunLike.congr_fun (tower (X := X) (show V.val ≤ U.val from h) le_top) s

@[simp] lemma sres_sres {U V W : X.affineOpens} (h : W ≤ V) (h' : V ≤ U) (s : Γ(X, U)) :
    sres h (sres h' s) = sres (h.trans h') s :=
  DFunLike.congr_fun (tower (X := X) (show W.val ≤ V.val from h) (show V.val ≤ U.val from h')) s

/-- Restrict an ideal section to a smaller affine open. -/
def resLE (I : X.IdealSheafData) {U V : X.affineOpens} (h : V ≤ U) (x : I.ideal U) :
    I.ideal V :=
  ⟨sres h x.val, I.ideal_le_comap_ideal h x.property⟩

@[simp] lemma coe_resLE (I : X.IdealSheafData) {U V : X.affineOpens} (h : V ≤ U)
    (x : I.ideal U) : (I.resLE h x : Γ(X, V)) = sres h (x : Γ(X, U)) := rfl

/-- Families of linear maps on affine opens. -/
abbrev ChartMaps (I J : X.IdealSheafData) :=
  ∀ U : X.affineOpens, I.ideal U →ₗ[Γ(X, U)] J.ideal U

/-- Compatibility as an additive condition on all chart maps. -/
def compatibleMaps (I J : X.IdealSheafData) : AddSubgroup (ChartMaps I J) where
  carrier := {a | ∀ {U V : X.affineOpens} (h : V ≤ U) (x : I.ideal U),
    (a V (I.resLE h x) : Γ(X, V)) = sres h (a U x : Γ(X, U))}
  zero_mem' := by
    intro U V h x
    exact (map_zero (sres h)).symm
  add_mem' := by
    intro a b ha hb U V h x
    exact (congrArg₂ (· + ·) (ha h x) (hb h x)).trans (map_add (sres h) _ _).symm
  neg_mem' := by
    intro a ha U V h x
    exact (congrArg Neg.neg (ha h x)).trans (map_neg (sres h) _).symm

/-- A morphism of ideal sheaves on affine opens. -/
structure IdealHom (I J : X.IdealSheafData) : Type u where
  /-- The linear map on each affine open. -/
  app : ChartMaps I J
  /-- Compatibility with restriction of sections. -/
  coe_app_resLE : ∀ {U V : X.affineOpens} (h : V ≤ U) (x : I.ideal U),
    (app V (I.resLE h x) : Γ(X, V)) = sres h (app U x : Γ(X, U))

namespace IdealHom

variable {I J K : X.IdealSheafData}

theorem compatible (a : IdealHom I J) : a.app ∈ compatibleMaps I J :=
  by intro U V h x; exact a.coe_app_resLE h x

@[ext]
lemma ext {φ ψ : IdealHom I J} (h : φ.app = ψ.app) : φ = ψ := by
  obtain ⟨a, ha⟩ := φ
  obtain ⟨b, hb⟩ := ψ
  change a = b at h
  subst b
  rfl

instance : Zero (IdealHom I J) := ⟨⟨0, (compatibleMaps I J).zero_mem⟩⟩
instance : Add (IdealHom I J) :=
  ⟨fun a b => ⟨a.app + b.app, (compatibleMaps I J).add_mem a.compatible b.compatible⟩⟩
instance : Sub (IdealHom I J) :=
  ⟨fun a b => ⟨a.app - b.app, (compatibleMaps I J).sub_mem a.compatible b.compatible⟩⟩
instance : Neg (IdealHom I J) :=
  ⟨fun a => ⟨-a.app, (compatibleMaps I J).neg_mem a.compatible⟩⟩
instance : SMul ℕ (IdealHom I J) :=
  ⟨fun n a => ⟨n • a.app, (compatibleMaps I J).nsmul_mem a.compatible n⟩⟩
instance : SMul ℤ (IdealHom I J) :=
  ⟨fun n a => ⟨n • a.app, (compatibleMaps I J).zsmul_mem a.compatible n⟩⟩

@[simp] lemma zero_app (U : X.affineOpens) : (0 : IdealHom I J).app U = 0 := rfl
@[simp] lemma add_app (φ ψ : IdealHom I J) (U : X.affineOpens) :
    (φ + ψ).app U = φ.app U + ψ.app U := rfl
@[simp] lemma neg_app (φ : IdealHom I J) (U : X.affineOpens) : (-φ).app U = -φ.app U := rfl
@[simp] lemma sub_app (φ ψ : IdealHom I J) (U : X.affineOpens) :
    (φ - ψ).app U = φ.app U - ψ.app U := rfl
@[simp] lemma nsmul_app (n : ℕ) (φ : IdealHom I J) (U : X.affineOpens) :
    (n • φ).app U = n • φ.app U := rfl
@[simp] lemma zsmul_app (n : ℤ) (φ : IdealHom I J) (U : X.affineOpens) :
    (n • φ).app U = n • φ.app U := rfl

theorem faithful : Function.Injective (@app X I J) :=
  fun _ _ => IdealHom.ext

instance : AddCommGroup (IdealHom I J) :=
  Function.Injective.addCommGroup app faithful rfl (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl)

instance : SMul Γ(X, ⊤) (IdealHom I J) where
  smul r a := ⟨fun U => sresTop U r • a.app U, by
    intro U V h x
    change sresTop V r * (a.app V (I.resLE h x) : Γ(X, V)) =
      sres h (sresTop U r * (a.app U x : Γ(X, U)))
    rw [map_mul, sres_sresTop, coe_app_resLE]⟩

@[simp] lemma smul_app (s : Γ(X, ⊤)) (φ : IdealHom I J) (U : X.affineOpens) :
    (s • φ).app U = sresTop U s • φ.app U := rfl

instance : Module Γ(X, ⊤) (IdealHom I J) := by
  let scalars (U : X.affineOpens) : Module Γ(X, ⊤) (I.ideal U →ₗ[Γ(X, U)] J.ideal U) :=
    Module.compHom _ (sresTop U)
  let eval : IdealHom I J →+ ChartMaps I J :=
    { toFun := app, map_zero' := rfl, map_add' := fun _ _ => rfl }
  exact Function.Injective.module Γ(X, ⊤) eval faithful (fun _ _ => rfl)

/-- The morphism induced by inclusion of ideals. -/
def ofLE (h : I ≤ J) : IdealHom I J :=
  ⟨fun U => Submodule.inclusion (h U), by intro U V e x; rfl⟩

@[simp] lemma coe_ofLE_app (h : I ≤ J) (U : X.affineOpens) (x : I.ideal U) :
    ((ofLE h).app U x : Γ(X, U)) = x := rfl

/-- Identity morphism of an ideal sheaf. -/
protected def id (I : X.IdealSheafData) : IdealHom I I :=
  ⟨fun _ => LinearMap.id, by intro U V h x; rfl⟩

@[simp] lemma id_app (I : X.IdealSheafData) (U : X.affineOpens) (x : I.ideal U) :
    (IdealHom.id I).app U x = x := rfl

/-- Composition of ideal sheaf morphisms. -/
def comp (ψ : IdealHom J K) (φ : IdealHom I J) : IdealHom I K :=
  ⟨fun U => (ψ.app U).comp (φ.app U), by
    intro U V h x
    exact (congrArg (fun y => (ψ.app V y : Γ(X, V)))
      (show φ.app V (I.resLE h x) = J.resLE h (φ.app U x) from
        Subtype.ext (φ.coe_app_resLE h x))).trans (ψ.coe_app_resLE h _)⟩

@[simp] lemma comp_app (ψ : IdealHom J K) (φ : IdealHom I J) (U : X.affineOpens)
    (x : I.ideal U) : (ψ.comp φ).app U x = ψ.app U (φ.app U x) := rfl

/-- Right multiplication by a global section. -/
def mulRight (I J : X.IdealSheafData) (s : Γ(X, ⊤))
    (hs : ∀ U : X.affineOpens, sresTop U s ∈ J.ideal U) : IdealHom I (I * J) :=
  ⟨fun U => ((LinearMap.mulRight Γ(X, U) (sresTop U s)).comp (I.ideal U).subtype).codRestrict
    ((I * J).ideal U) (fun x => by rw [ideal_mul]; exact Ideal.mul_mem_mul x.property (hs U)),
    by
      intro U V h x
      exact (congrArg (sres h x.val * ·) (sres_sresTop h s).symm).trans (map_mul _ _ _).symm⟩

@[simp] lemma coe_mulRight_app (I J : X.IdealSheafData) (s : Γ(X, ⊤))
    (hs : ∀ U : X.affineOpens, sresTop U s ∈ J.ideal U) (U : X.affineOpens) (x : I.ideal U) :
    ((mulRight I J s hs).app U x : Γ(X, U)) = x * sresTop U s :=
  rfl

/-- Restriction of a chart image is exactly the smaller chart image. -/
theorem image_restrict (φ : IdealHom I J) {U V : X.affineOpens} (h : V ≤ U) :
    Ideal.map (sres h) (LinearMap.range ((J.ideal U).subtype ∘ₗ φ.app U)) =
      LinearMap.range ((J.ideal V).subtype ∘ₗ φ.app V) := by
  let L := Ideal.map (sres h) (LinearMap.range ((J.ideal U).subtype ∘ₗ φ.app U))
  have gen (x : I.ideal U) : (φ.app V (I.resLE h x) : Γ(X, V)) ∈ L := by
    rw [coe_app_resLE]
    exact Ideal.mem_map_of_mem (sres h) (show (φ.app U x : Γ(X, U)) ∈
      LinearMap.range ((J.ideal U).subtype ∘ₗ φ.app U) from ⟨x, rfl⟩)
  refine le_antisymm (Ideal.map_le_iff_le_comap.mpr ?_) ?_
  · rintro _ ⟨x, rfl⟩
    exact ⟨I.resLE h x, φ.coe_app_resLE h x⟩
  · have lift (z : Γ(X, V)) (hz : z ∈ Submodule.span Γ(X, V) (sres h '' (I.ideal U : Set Γ(X,
      U)))) :
        ∀ e : z ∈ I.ideal V, (φ.app V ⟨z, e⟩ : Γ(X, V)) ∈ L := by
      induction hz using Submodule.span_induction with
      | mem z hz =>
        obtain ⟨x, hx, rfl⟩ := hz
        exact fun _ => gen ⟨x, hx⟩
      | zero =>
        intro _
        change (φ.app V 0 : Γ(X, V)) ∈ L
        rw [map_zero]
        exact L.zero_mem
      | add x y mx my hx hy =>
        intro _
        have ax : x ∈ I.ideal V := (I.map_ideal h).le mx
        have ay : y ∈ I.ideal V := (I.map_ideal h).le my
        change (φ.app V (⟨x, ax⟩ + ⟨y, ay⟩) : Γ(X, V)) ∈ L
        rw [map_add]
        exact L.add_mem (hx ax) (hy ay)
      | smul a x mx hx =>
        intro _
        have ax : x ∈ I.ideal V := (I.map_ideal h).le mx
        change (φ.app V (a • (⟨x, ax⟩ : I.ideal V)) : Γ(X, V)) ∈ L
        rw [map_smul]
        exact L.smul_mem a (hx ax)
    rintro _ ⟨x, rfl⟩
    exact lift x.val ((I.map_ideal h).ge x.property) x.property

/-- The ideal sheaf given by the image on each affine open. -/
def range (φ : IdealHom I J) : X.IdealSheafData where
  ideal U := LinearMap.range ((J.ideal U).subtype.comp (φ.app U))
  map_ideal_basicOpen U f := φ.image_restrict (X.affineBasicOpen_le f)

@[simp] lemma ideal_range (φ : IdealHom I J) (U : X.affineOpens) :
    φ.range.ideal U = LinearMap.range ((J.ideal U).subtype ∘ₗ φ.app U) := rfl

lemma range_le (φ : IdealHom I J) : φ.range ≤ J :=
  le_def.mpr fun _ => (LinearMap.range_comp_le_range _ _).trans (Submodule.range_subtype _).le

end IdealHom

end AlgebraicGeometry.Scheme.IdealSheafData

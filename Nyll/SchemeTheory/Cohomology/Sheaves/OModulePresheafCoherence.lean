/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.Cohomology.Sheaves.OModulePresheafConstructions
public import Nyll.SchemeTheory.Cohomology.Sheaves.BasicOpenLocalization
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic.Choose
import Mathlib.Data.Fin.Tuple.Basic
import Nyll.SchemeTheory.Cohomology.Sheaves.ModuleSheafPresheaf
import StacksFrontier.AlgebraicGeometry.AffineQcohPushforward.Basic

/-!
# Coherence of operations on module presheaves

Kernels, images, cokernels, products and finite powers preserve the appropriate coherence
properties. The unit presheaf and its pushforward along a closed immersion are coherent and
quasicoherent.
-/

public section

open CategoryTheory TopologicalSpace Opposite

universe u

namespace AlgebraicGeometry.OModulePresheaf

variable {R : Type u} [CommRing R] {V : Scheme.{u}} {π : V ⟶ Spec (.of R)}

section KerImCoker

variable {F G : OModulePresheaf π} (φ : Hom F G)

private theorem coherent_quotient {A B : OModulePresheaf π} (q : Hom A B)
    (hq : ∀ W, Function.Surjective (q.app W)) (h : A.IsCoherent) : B.IsCoherent := by
  intro U
  have := h U
  exact Module.Finite.of_surjective (q.appSections U.val) (hq U.val)

theorem isCoherent_ker [IsLocallyNoetherian V] (hF : F.IsCoherent) : (ker φ).IsCoherent := by
  intro U
  have := hF U
  have := IsLocallyNoetherian.component_noetherian U
  have : _root_.IsNoetherian Γ(V, U.val) (F.obj U.val) :=
    isNoetherian_of_isNoetherianRing_of_finite _ _
  exact Module.Finite.of_fg (IsNoetherian.noetherian (LinearMap.ker (φ.appSections U.val)))

theorem isCoherent_im (hF : F.IsCoherent) : (im φ).IsCoherent :=
  coherent_quotient (kerImSES φ).proj (kerImSES φ).surjective hF

theorem isCoherent_coker (hG : G.IsCoherent) : (coker φ).IsCoherent :=
  coherent_quotient (imCokerSES φ).proj (imCokerSES φ).surjective hG

/-- Kernels commute with localization on an affine chart. -/
theorem isQuasicoherent_ker (hF : F.IsQuasicoherent) (hG : G.IsQuasicoherent) :
    (ker φ).IsQuasicoherent := by
  apply isQuasicoherent_of_localized_range (kerImSES φ).inc (kerImSES φ).injective hF
  intro U f
  let := chartModule U f F
  let := chartModule U f G
  have := hF.localized U f
  have := hG.localized U f
  have image : LinearMap.range ((kerImSES φ).inc.appSections U.val) =
      LinearMap.ker (φ.appSections U.val) := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      exact y.property
    · exact fun hx => ⟨⟨x, hx⟩, rfl⟩
  change ∀ x : (ker φ).obj (V.basicOpen f), x.val ∈
    (LinearMap.range ((kerImSES φ).inc.appSections U.val)).localized₀ (.powers f) (chartRes U f F)
  intro x
  rw [image, ← LinearMap.ker_localizedMap_eq_localized₀_ker (.powers f)
    (chartRes U f F) (chartRes U f G), LinearMap.mem_ker, φ.chartMap U f hF hG x.val]
  exact LinearMap.mem_ker.mp x.property

/-- Image sections are precisely the range of the localized section map. -/
theorem isQuasicoherent_im (hF : F.IsQuasicoherent) (hG : G.IsQuasicoherent) :
    (im φ).IsQuasicoherent := by
  apply isQuasicoherent_of_localized_range (imCokerSES φ).inc (imCokerSES φ).injective hG
  intro U f
  let := chartModule U f F
  let := chartModule U f G
  have := hF.localized U f
  have := hG.localized U f
  have image : LinearMap.range ((imCokerSES φ).inc.appSections U.val) =
      LinearMap.range (φ.appSections U.val) := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      exact y.property
    · exact fun hx => ⟨⟨x, hx⟩, rfl⟩
  change ∀ x : (im φ).obj (V.basicOpen f), x.val ∈
    (LinearMap.range ((imCokerSES φ).inc.appSections U.val)).localized₀ (.powers f) (chartRes U f G)
  intro x
  rw [image, ← LinearMap.range_localizedMap_eq_localized₀_range (.powers f)
    (chartRes U f F) (chartRes U f G)]
  obtain ⟨y, hy⟩ := x.property
  exact ⟨y, (φ.chartMap U f hF hG y).trans hy⟩

theorem isQuasicoherent_coker (hG : G.IsQuasicoherent) (hF : F.IsQuasicoherent) :
    (coker φ).IsQuasicoherent := by
  let E := imCokerSES φ
  exact isQuasicoherent_of_affine_exact E.inc.toAffHom E.proj.toAffHom
    (fun U => E.surjective U.val) (fun U => E.exact U.val) (isQuasicoherent_im φ hF hG) hG

end KerImCoker

section UniformBounds

variable {F : OModulePresheaf π} (h : F.IsQuasicoherent) (U : V.affineOpens) (f : Γ(V, U.val))

include h in
theorem eventually_lifts (x : F.obj (V.basicOpen f)) :
    Filter.Eventually (fun n : ℕ => ∃ y, F.res (V.basicOpen_le f) y =
      (V.presheaf.map (homOfLE (V.basicOpen_le f)).op).hom (f ^ n) • x) Filter.atTop := by
  obtain ⟨m, y, eq⟩ := (h U f).1 x
  refine Filter.eventually_atTop.mpr ⟨m, fun n hn => ⟨(f ^ (n - m) : Γ(V, U.val)) • y, ?_⟩⟩
  rw [F.res_smul, eq, smul_smul, ← map_mul, ← pow_add, Nat.sub_add_cancel hn]

include h in
theorem eventually_killed (x : F.obj U.val) (hx : F.res (V.basicOpen_le f) x = 0) :
    Filter.Eventually (fun n : ℕ => (f ^ n : Γ(V, U.val)) • x = 0) Filter.atTop := by
  obtain ⟨m, hm⟩ := (h U f).2 x hx
  refine Filter.eventually_atTop.mpr ⟨m, fun n hn => ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_comm, pow_add, mul_smul, hm, smul_zero]

end UniformBounds

theorem isCoherent_prod {F G : OModulePresheaf π} (hF : F.IsCoherent) (hG : G.IsCoherent) :
    (F.prod G).IsCoherent := by
  intro U
  have := hF U
  have := hG U
  exact Module.Finite.prod

theorem isQuasicoherent_prod {F G : OModulePresheaf π} (hF : F.IsQuasicoherent)
    (hG : G.IsQuasicoherent) : (F.prod G).IsQuasicoherent := by
  intro U f
  constructor
  · intro x
    obtain ⟨n, ⟨a, ha⟩, b, hb⟩ := ((eventually_lifts hF U f x.1).and
      (eventually_lifts hG U f x.2)).exists
    exact ⟨n, (a, b), Prod.ext ha hb⟩
  · intro x hx
    obtain ⟨n, ha, hb⟩ := ((eventually_killed hF U f x.1 (congrArg Prod.fst hx)).and
      (eventually_killed hG U f x.2 (congrArg Prod.snd hx))).exists
    exact ⟨n, Prod.ext ha hb⟩

theorem isCoherent_pow {F : OModulePresheaf π} (n : ℕ) (hF : F.IsCoherent) :
    (F.pow n).IsCoherent := by
  intro U
  have := hF U
  exact Module.Finite.pi

theorem isQuasicoherent_pow {F : OModulePresheaf π} (n : ℕ) (hF : F.IsQuasicoherent) :
    (F.pow n).IsQuasicoherent := by
  intro U f
  constructor
  · intro x
    obtain ⟨k, all⟩ := (Filter.eventually_all.mpr fun i : Fin n =>
      eventually_lifts hF U f (x i)).exists
    choose y hy using all
    exact ⟨k, y, funext hy⟩
  · intro x hx
    obtain ⟨k, all⟩ := (Filter.eventually_all.mpr fun i : Fin n =>
      eventually_killed hF U f (x i) (congrFun hx i)).exists
    exact ⟨k, funext all⟩

/-- Transport the principal-open test to a specified equal open, keeping
the restriction arrow used by the ambient presheaf. -/
theorem on_equal_open {F : OModulePresheaf π} (h : F.IsQuasicoherent)
    (U : V.affineOpens) (f : Γ(V, U.val)) {W : V.Opens} (e : W = V.basicOpen f)
    (le : W ≤ U.val) :
    (∀ x : F.obj W, ∃ m : ℕ, ∃ y, F.res le y =
      (V.presheaf.map (homOfLE le).op).hom (f ^ m) • x) ∧
    (∀ y, F.res le y = 0 → ∃ m : ℕ, (f ^ m : Γ(V, U.val)) • y = 0) := by
  subst W
  exact h U f

theorem isQuasicoherent_restrOpen {F : OModulePresheaf π} (W₀ : V.Opens)
    (haff : ∀ U : V.affineOpens, IsAffineOpen (U.val ⊓ W₀)) (hF : F.IsQuasicoherent) :
    (F.restrOpen W₀).IsQuasicoherent := by
  intro U f
  let g := (V.presheaf.map (homOfLE (inf_le_left : U.val ⊓ W₀ ≤ U.val)).op).hom f
  have e : V.basicOpen f ⊓ W₀ = V.basicOpen g := by
    dsimp only [g]
    rw [Scheme.basicOpen_res, inf_right_comm, inf_eq_right.mpr (V.basicOpen_le f)]
  obtain ⟨lift, kill⟩ := on_equal_open hF ⟨_, haff U⟩ g e
    (inf_le_inf_right W₀ (V.basicOpen_le f))
  constructor
  · intro x
    obtain ⟨m, y, eq⟩ := lift x
    refine ⟨m, y, eq.trans ?_⟩
    change _ = (V.presheaf.map (homOfLE (inf_le_left : V.basicOpen f ⊓ W₀ ≤ V.basicOpen f)).op).hom
      ((V.presheaf.map (homOfLE (V.basicOpen_le f)).op).hom (f ^ m)) •
      (show F.obj (V.basicOpen f ⊓ W₀) from x)
    simp only [g, map_pow, ← CommRingCat.comp_apply, ← V.presheaf.map_comp, ← op_comp, homOfLE_comp]
  · intro y hy
    obtain ⟨m, hm⟩ := kill y hy
    refine ⟨m, ?_⟩
    change (V.presheaf.map (homOfLE (inf_le_left : U.val ⊓ W₀ ≤ U.val)).op).hom (f ^ m) •
      (show F.obj (U.val ⊓ W₀) from y) = 0
    rw [map_pow]
    exact hm

theorem isCoherent_unit (π : V ⟶ Spec (.of R)) : (unit π).IsCoherent :=
  fun U => Module.Finite.self Γ(V, U.val)

theorem isQuasicoherent_unit (π : V ⟶ Spec (.of R)) : (unit π).IsQuasicoherent := by
  have : (SheafOfModules.unit V.ringCatSheaf).IsQuasicoherent :=
    Stacks.AlgebraicGeometry.AffineQcohPushforward.isQuasicoherent_unit V
  intro U f
  exact Scheme.Modules.toOModulePresheaf_isQuasicoherent π (SheafOfModules.unit V.ringCatSheaf) U f

/-- An affine map preserves quasicoherence on all affine test opens. -/
theorem isQuasicoherent_pushforward {Z : Scheme.{u}} (i : Z ⟶ V) [IsAffineHom i]
    (F : OModulePresheaf (i ≫ π)) (hFq : F.IsQuasicoherent) :
    (pushforward π i F).IsQuasicoherent := by
  intro U f
  let g := (i.appLE U.val (i ⁻¹ᵁ U.val) le_rfl).hom f
  have e : i ⁻¹ᵁ V.basicOpen f = Z.basicOpen g := by
    dsimp only [g]
    rw [Scheme.Hom.appLE_eq_app]
    exact Scheme.preimage_basicOpen i f
  let le := (Opens.map i.base).monotone (V.basicOpen_le f)
  obtain ⟨lift, kill⟩ := on_equal_open hFq ⟨_, U.property.preimage i⟩ g e le
  constructor
  · intro x
    obtain ⟨m, y, eq⟩ := lift x
    refine ⟨m, y, eq.trans ?_⟩
    change _ = (i.appLE (V.basicOpen f) (i ⁻¹ᵁ V.basicOpen f) le_rfl).hom
      ((V.presheaf.map (homOfLE (V.basicOpen_le f)).op).hom (f ^ m)) •
      (show F.obj (i ⁻¹ᵁ V.basicOpen f) from x)
    dsimp only [g]
    rw [← map_pow, ← CommRingCat.comp_apply, ← CommRingCat.comp_apply (f := V.presheaf.map _),
      Scheme.Hom.appLE_map, Scheme.Hom.map_appLE]
  · intro y hy
    obtain ⟨m, hm⟩ := kill y hy
    refine ⟨m, ?_⟩
    change (i.appLE U.val (i ⁻¹ᵁ U.val) le_rfl).hom (f ^ m) •
      (show F.obj (i ⁻¹ᵁ U.val) from y) = 0
    rw [map_pow]
    exact hm

section ClosedPushforward

variable {Z : Scheme.{u}} (i : Z ⟶ V) [IsClosedImmersion i]
variable (F : OModulePresheaf (i ≫ π))

theorem isCoherent_pushforward (hFc : F.IsCoherent) : (pushforward π i F).IsCoherent := by
  intro U
  let S := Γ(V, U.val)
  let T := Γ(Z, i ⁻¹ᵁ U.val)
  let : Algebra S T := (i.appLE U.val (i ⁻¹ᵁ U.val) le_rfl).hom.toAlgebra
  let : Module S (F.obj (i ⁻¹ᵁ U.val)) := (pushforward π i F).moduleSections U.val
  have : IsScalarTower S T (F.obj (i ⁻¹ᵁ U.val)) :=
    IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  have onto : Function.Surjective (algebraMap S T) := by
    change Function.Surjective (i.appLE U.val (i ⁻¹ᵁ U.val) le_rfl).hom
    rw [Scheme.Hom.appLE_eq_app]
    exact i.app_surjective U.val U.property
  have := hFc ⟨_, U.property.preimage i⟩
  have finite : (⊤ : Submodule T (F.obj (i ⁻¹ᵁ U.val))).FG := Module.Finite.fg_top
  exact ⟨finite.restrictScalars_of_surjective onto⟩

end ClosedPushforward

/-- Extend a tuple of sections by a zero last entry. -/
private noncomputable def appendZero {M : Type u} [AddCommGroup M] [Module R M] (m : ℕ) :
    (Fin m → M) →ₗ[R] (Fin (m + 1) → M) where
  toFun x := Fin.snoc (show Fin m → _ from x) 0
  map_add' x y := by
    funext j
    refine Fin.lastCases ?_ (fun k => ?_) j <;>
      simp only [Fin.snoc_last, Fin.snoc_castSucc, Pi.add_apply, add_zero]
  map_smul' r x := by
    funext j
    refine Fin.lastCases ?_ (fun k => ?_) j <;>
      simp only [Fin.snoc_last, Fin.snoc_castSucc, Pi.smul_apply, RingHom.id_apply, smul_zero]

/-- Split the last component off a finite power of a presheaf. -/
noncomputable def AffSES.powSucc (F : OModulePresheaf π) (m : ℕ) :
    AffSES (F.pow m) (F.pow (m + 1)) F where
  inc := {
    app := fun U => appendZero (R := R) (M := F.obj U.val) m
    app_smul := by
      intro U a x
      change (Fin.snoc (a • (show Fin m → F.obj U.val from x)) 0 : Fin (m + 1) → F.obj U.val) =
        a • (Fin.snoc (show Fin m → _ from x) 0 : Fin (m + 1) → F.obj U.val)
      funext j
      refine Fin.lastCases ?_ (fun k => ?_) j
      · erw [Fin.snoc_last, Pi.smul_apply, Fin.snoc_last, smul_zero]
      · erw [Fin.snoc_castSucc, Pi.smul_apply, Pi.smul_apply, Fin.snoc_castSucc]
    naturality := by
      intro U U' h
      refine LinearMap.ext fun x => funext fun j => ?_
      change (Fin.snoc (fun k : Fin m => F.res h (x k)) 0 : Fin (m + 1) → F.obj U.val) j =
        F.res h ((Fin.snoc (show Fin m → _ from x) 0 : Fin (m + 1) → F.obj U'.val) j)
      refine Fin.lastCases ?_ (fun k => ?_) j
      · erw [Fin.snoc_last, Fin.snoc_last, map_zero]
      · erw [Fin.snoc_castSucc, Fin.snoc_castSucc]
  }
  proj := {
    app := fun U => LinearMap.proj (R := R) (φ := fun _ : Fin (m + 1) => F.obj U.val) (Fin.last m)
    app_smul := fun _ _ _ => rfl
    naturality := fun _ => rfl
  }
  injective U x y h := by
    funext j
    have eq := congrFun h j.castSucc
    change (Fin.snoc (show Fin m → _ from x) 0 : Fin (m + 1) → F.obj U.val) j.castSucc =
      (Fin.snoc (show Fin m → _ from y) 0 : Fin (m + 1) → F.obj U.val) j.castSucc at eq
    erw [Fin.snoc_castSucc, Fin.snoc_castSucc] at eq
    exact eq
  surjective _ x := ⟨fun _ => x, rfl⟩
  exact U := by
    ext x
    rw [LinearMap.mem_ker]
    constructor
    · rintro ⟨y, rfl⟩
      change (Fin.snoc (show Fin m → _ from y) 0 : Fin (m + 1) → F.obj U.val) (Fin.last m) = 0
      erw [Fin.snoc_last]
    · intro hx
      refine ⟨fun j => x j.castSucc, funext fun j => ?_⟩
      change (Fin.snoc (fun k : Fin m => x k.castSucc) 0 : Fin (m + 1) → F.obj U.val) j = x j
      refine Fin.lastCases ?_ (fun k => ?_) j
      · erw [Fin.snoc_last]
        exact hx.symm
      · rw [Fin.snoc_castSucc]

end AlgebraicGeometry.OModulePresheaf

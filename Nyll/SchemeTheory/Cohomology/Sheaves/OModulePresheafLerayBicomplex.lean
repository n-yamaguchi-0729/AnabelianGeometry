/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.Cohomology.Cech.OrderedAffineCoverCech
public import Nyll.SchemeTheory.Cohomology.Cech.OrderedAffineCoverOf

public import Nyll.SchemeTheory.Cohomology.Sheaves.OModulePresheafConstructions
public import Nyll.SchemeTheory.Cohomology.Cech.LinearConnectingMap

import StacksFrontier.AlgebraicGeometry.Modules.AlternatingCechModuleBaseChange
import StacksFrontier.AlgebraicGeometry.RelativeCechComplex.UniversalPushforward

/-! # The two Čech directions of the Leray complex

Each slice is an ordinary ordered Čech complex. The relative groups arise
from the cochain presheaves by taking the kernel of the differential
and quotienting by the preceding image.
-/

@[expose] public noncomputable section

namespace AlgebraicGeometry.OModulePresheaf.Leray

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite

section FiberAffine

variable {R : Type u} [CommRing R] {V' Z : Scheme.{u}}

theorem _root_.AlgebraicGeometry.Scheme.OrderedAffineCover.fiberAffineOpen
    (p : V' ⟶ Z) (πZ : Z ⟶ Spec (CommRingCat.of R)) [IsSeparated πZ]
    {W : V'.Opens} (hW : IsAffineOpen W) {U : Z.Opens} (hU : IsAffineOpen U) :
    IsAffineOpen (W ⊓ (Opens.map p.base).obj U) := by
  have : IsAffine (W : Scheme.{u}) := hW
  have : IsAffineHom (W.ι ≫ p) := IsAffineHom.of_comp (W.ι ≫ p) πZ
  exact Stacks.AlgebraicGeometry.UniversalPushforward.isAffineOpen_inf_preimage_of_isAffineHom
    p W hU

/-- The affine cover of a preimage open induced by the given affine cover. -/
def restrictToPreimage
    (p : V' ⟶ Z) (πZ : Z ⟶ Spec (CommRingCat.of R)) [IsSeparated πZ]
    (K' : Scheme.OrderedAffineCover V') {U : Z.Opens} (hU : IsAffineOpen U) :
    Scheme.OrderedAffineCoverOf ((Opens.map p.base).obj U) :=
  K'.onOpen _ fun i => Scheme.OrderedAffineCover.fiberAffineOpen p πZ (K'.isAffineOpen i) hU

/-- Pull the base charts back to an affine open upstairs. -/
def rowCover (p : V' ⟶ Z) (πZ : Z ⟶ Spec (CommRingCat.of R)) [IsSeparated πZ]
    (K : Z.OrderedAffineCover) {T : V'.Opens} (hT : IsAffineOpen T) :
    V'.OrderedAffineCoverOf T where
  ι := K.ι
  U i := T ⊓ (p ⁻¹ᵁ K.U i)
  isAffineOpen i := Scheme.OrderedAffineCover.fiberAffineOpen p πZ hT (K.isAffineOpen i)
  iSup_eq := by
    rw [← inf_iSup_eq, Scheme.Hom.iSup_preimage_eq_top p K.iSup_eq_top, inf_top_eq]

/-- Intersecting a row of pullback charts commutes with restriction to any open. -/
theorem inter_row (p : V' ⟶ Z) (K : Z.OrderedAffineCover) (T : V'.Opens)
    {a : ℕ} (σ : K.Idx a) :
    (⨅ j, T ⊓ p ⁻¹ᵁ K.U (σ.val j)) = T ⊓ p ⁻¹ᵁ K.inter σ := by
  change _ = T ⊓ p ⁻¹ᵁ (⨅ j, K.U (σ.val j))
  rw [Stacks.Cech.preimage_iInf p (fun j => K.U (σ.val j)), ← inf_iInf]

@[simp] theorem restrictToPreimage_U
    (p : V' ⟶ Z) (πZ : Z ⟶ Spec (CommRingCat.of R)) [IsSeparated πZ]
    (K' : Scheme.OrderedAffineCover V') {U : Z.Opens} (hU : IsAffineOpen U) (i : K'.ι) :
    (restrictToPreimage p πZ K' hU).U i = K'.U i ⊓ (Opens.map p.base).obj U := rfl

end FiberAffine

section LerayDC

variable {R : Type u} [CommRing R] {V' Z : Scheme.{u}}
variable (p : V' ⟶ Z) (πZ : Z ⟶ Spec (CommRingCat.of R))
variable (K : Scheme.OrderedAffineCover Z) (K' : Scheme.OrderedAffineCover V')

/-- The intersection open associated to a horizontal and a vertical Čech index. -/
abbrev biOpen (a b : ℕ)
    (σ : K.Idx a) (τ : K'.Idx b) : V'.Opens :=
  K'.inter τ ⊓ (Opens.map p.base).obj (K.inter σ)

/-- The pairs of horizontal and vertical Čech indices. -/
abbrev BiIdx (a b : ℕ) : Type u :=
  K.Idx a × K'.Idx b

/-- The section modules forming the Leray bicomplex. -/
abbrev biC (a b : ℕ) : Type u :=
  ∀ στ : BiIdx K K' a b,
    (OModulePresheaf.unit (p ≫ πZ)).obj (biOpen p K K' a b στ.1 στ.2)

instance biC_abGrp (a b : ℕ) :
    AddCommGroup (biC p πZ K K' a b) :=
  inferInstanceAs (AddCommGroup (∀ στ : BiIdx K K' a b,
    (OModulePresheaf.unit (p ≫ πZ)).obj (biOpen p K K' a b στ.1 στ.2)))

instance biC_module (a b : ℕ) :
    Module R (biC p πZ K K' a b) :=
  inferInstanceAs (Module R (∀ στ : BiIdx K K' a b,
    (OModulePresheaf.unit (p ≫ πZ)).obj (biOpen p K K' a b στ.1 στ.2)))

theorem biC_subsingleton (a b : ℕ)
    (h : max (Fintype.card K.ι) (Fintype.card K'.ι) ≤ a
          ∨ max (Fintype.card K.ι) (Fintype.card K'.ι) ≤ b) :
    Subsingleton (biC p πZ K K' a b) := by
  constructor
  intro x y
  funext t
  rcases h with ha | hb
  · have := K.isEmpty_idx_of_card_le ((le_max_left _ _).trans ha)
    exact (this.false t.1).elim
  · have := K'.isEmpty_idx_of_card_le ((le_max_right _ _).trans hb)
    exact (this.false t.2).elim

end LerayDC

/-- A natural family of base-linear maps commutes with the ordered differential.
No affineness hypotheses are needed for a family defined on every open. -/
theorem natural_d {R : Type u} [CommRing R] {X : Scheme.{u}} {π : X ⟶ Spec (.of R)}
    (F G : OModulePresheaf π) (L : X.OrderedAffineCover)
    (T : ∀ W, F.obj W →ₗ[R] G.obj W)
    (nat : ∀ {W W'} (h : W ≤ W') x, T W (F.res h x) = G.res h (T W' x))
    (q : ℕ) (x : F.cochain L q) :
    (fun s : L.Idx (q + 1) => T (L.inter s) (F.d L q x s)) =
      G.d L q (fun s : L.Idx q => T (L.inter s) (x s)) := by
  funext s
  simp only [OModulePresheaf.d_apply]
  erw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  erw [map_zsmul, nat]
  rfl

section RelAlt

variable {R : Type u} [CommRing R] {V' Z : Scheme.{u}}
variable (p : V' ⟶ Z) (πZ : Z ⟶ Spec (CommRingCat.of R))
variable (K' : Scheme.OrderedAffineCover V')

/-- Restrict the coefficient presheaf over the inverse image of an open. -/
def pushOpen (U : Z.Opens) : OModulePresheaf (p ≫ πZ) :=
  (unit (p ≫ πZ)).restrOpen (p ⁻¹ᵁ U)

/-- Relative ordered Čech cochains over an open. -/
abbrev relAltC (U : Z.Opens) (b : ℕ) := (pushOpen p πZ U).cochain K' b

/-- The relative Čech differential. -/
def relAltd (U : Z.Opens) (b : ℕ) : relAltC p πZ K' U b →ₗ[R] relAltC p πZ K' U (b + 1) :=
  (pushOpen p πZ U).d K' b

theorem relAltd_apply' (U : Z.Opens) (b : ℕ)
    (f : relAltC p πZ K' U b) (τ : K'.Idx (b + 1)) :
    relAltd p πZ K' U b f τ
      = ∑ j : Fin (b + 2), ((-1 : ℤ) ^ (j : ℕ)) •
          (V'.presheaf.map (homOfLE (inf_le_inf_right ((Opens.map p.base).obj U)
            (CechCochains.inter_le_omit K'.U τ.val j))).op).hom
            (f (K'.face τ j)) :=
  (pushOpen p πZ U).d_apply K' b f τ

/-- Relative degree zero has no incoming differential. -/
def relAltHB (U : Z.Opens) : (b : ℕ) → Submodule R (LinearMap.ker (relAltd p πZ K' U b))
  | 0 => ⊥
  | b + 1 => LinearCech.boundaries (relAltd p πZ K' U) b

/-- Cohomology of the relative Čech complex. -/
abbrev relAltH (U : Z.Opens) (b : ℕ) :=
  ↥(LinearMap.ker (relAltd p πZ K' U b)) ⧸ relAltHB p πZ K' U b

/-- Sections on the source chart W, as a presheaf on the base. -/
def alongOpen (F : OModulePresheaf (p ≫ πZ)) (W : V'.Opens) : OModulePresheaf πZ where
  obj U := F.obj (W ⊓ p ⁻¹ᵁ U)
  module U := F.module _
  moduleSections U := Module.compHom _ (p.appLE U (W ⊓ p ⁻¹ᵁ U) inf_le_right).hom
  isScalarTower U := by
    let := Scheme.TwoAffineOpenCover.algebraOfHom πZ U
    let := Scheme.TwoAffineOpenCover.algebraOfHom (p ≫ πZ) (W ⊓ p ⁻¹ᵁ U)
    let ρ := (p.appLE U (W ⊓ p ⁻¹ᵁ U) inf_le_right).hom
    let : Module Γ(Z, U) (F.obj (W ⊓ p ⁻¹ᵁ U)) := Module.compHom _ ρ
    have compat (r : R) : ρ (algebraMap R Γ(Z, U) r) = algebraMap R Γ(V', W ⊓ p ⁻¹ᵁ U) r := by
      change ρ ((πZ.appLE ⊤ U le_top).hom _) = ((p ≫ πZ).appLE ⊤ (W ⊓ p ⁻¹ᵁ U) le_top).hom _
      dsimp only [ρ]
      rw [← CommRingCat.comp_apply]
      erw [Scheme.Hom.appLE_comp_appLE]
    refine ⟨fun r a x => ?_⟩
    change ρ (r • a) • x = r • (ρ a • x)
    rw [Algebra.smul_def, map_mul, compat, mul_smul, algebraMap_smul]
  res h := F.res (inf_le_inf_left W ((Opens.map p.base).monotone h))
  res_smul {U U'} h a x := by
    let k := inf_le_inf_left W ((Opens.map p.base).monotone h)
    have eq := F.res_smul k
      ((p.appLE U' (W ⊓ p ⁻¹ᵁ U') inf_le_right).hom a) x
    refine eq.trans ?_
    apply congrArg (fun z : Γ(V', W ⊓ p ⁻¹ᵁ U) => z • F.res k x)
    change _ = (p.appLE U (W ⊓ p ⁻¹ᵁ U) inf_le_right).hom
      ((Z.presheaf.map (homOfLE h).op).hom a)
    rw [← CommRingCat.comp_apply, ← CommRingCat.comp_apply (f := Z.presheaf.map _),
      Scheme.Hom.appLE_map, Scheme.Hom.map_appLE]
  res_refl U := F.res_refl (W ⊓ p ⁻¹ᵁ U)
  res_comp h k := F.res_comp (inf_le_inf_left W ((Opens.map p.base).monotone h))
    (inf_le_inf_left W ((Opens.map p.base).monotone k))

/-- Sections over intersections with the given open upstairs. -/
def pullOpen (W : V'.Opens) : OModulePresheaf πZ :=
  alongOpen p πZ (unit (p ≫ πZ)) W

/-- Products of the section presheaves, one factor per chart. -/
def chartFamilies (F : OModulePresheaf (p ≫ πZ)) {I : Type u} (T : I → V'.Opens) :
    OModulePresheaf πZ where
  obj U := ∀ i, F.obj (T i ⊓ p ⁻¹ᵁ U)
  module _ := inferInstance
  moduleSections U := @Pi.module _ _ _ _ _ fun τ => (alongOpen p πZ F (T τ)).moduleSections U
  isScalarTower U :=
    let := Scheme.TwoAffineOpenCover.algebraOfHom πZ U
    let : ∀ i, Module Γ(Z, U) (F.obj (T i ⊓ p ⁻¹ᵁ U)) :=
      fun i => (alongOpen p πZ F (T i)).moduleSections U
    ⟨fun r a x => funext fun τ =>
    ((alongOpen p πZ F (T τ)).isScalarTower U).smul_assoc r a (x τ)⟩
  res h := LinearMap.piMap (fun τ => (alongOpen p πZ F (T τ)).res h)
  res_smul h a x := funext fun τ => (alongOpen p πZ F (T τ)).res_smul h a (x τ)
  res_refl U := LinearMap.ext fun x => funext fun τ =>
    LinearMap.congr_fun ((alongOpen p πZ F (T τ)).res_refl U) (x τ)
  res_comp h k := LinearMap.ext fun x => funext fun τ =>
    LinearMap.congr_fun ((alongOpen p πZ F (T τ)).res_comp h k) (x τ)

/-- Presheaf of vertical cochains in the indicated degree. -/
def columns (b : ℕ) : OModulePresheaf πZ :=
  chartFamilies p πZ (unit (p ≫ πZ)) (fun τ : K'.Idx b => K'.inter τ)

instance relAltC_modΓ (U : Z.Opens) (b : ℕ) :
    Module Γ(Z, U) (relAltC p πZ K' U b) := (columns p πZ K' b).moduleSections U

instance relAltC_scalarTower (U : Z.Opens) (b : ℕ) :
    let := Scheme.OrderedAffineCoverOf.moduleSections πZ U
    IsScalarTower R Γ(Z, U) (relAltC p πZ K' U b) := (columns p πZ K' b).isScalarTower U

/-- Restriction of relative cochains along an inclusion of base opens. -/
def relRes {U U' : Z.Opens} (h : U ≤ U') (b : ℕ) :
    relAltC p πZ K' U' b →ₗ[R] relAltC p πZ K' U b :=
  (columns p πZ K' b).res h

theorem relRes_comm {U U' : Z.Opens} (h : U ≤ U') (b : ℕ) :
    relRes p πZ K' h (b + 1) ∘ₗ relAltd p πZ K' U' b =
      relAltd p πZ K' U b ∘ₗ relRes p πZ K' h b := by
  apply LinearMap.ext
  intro x
  refine natural_d (pushOpen p πZ U') (pushOpen p πZ U) K'
    (fun W => (pullOpen p πZ W).res h) ?_ b x
  intro W W' k y
  let F := unit (p ≫ πZ)
  exact (F.res_res (inf_le_inf_left W ((Opens.map p.base).monotone h))
    (inf_le_inf_right _ k) y).trans
      (F.res_res (inf_le_inf_right _ k) (inf_le_inf_left W' ((Opens.map p.base).monotone h)) y).symm

theorem relAltd_Γsmul (U : Z.Opens) (b : ℕ) (a : Γ(Z, U))
    (f : relAltC p πZ K' U b) :
    relAltd p πZ K' U b (a • f) = a • relAltd p πZ K' U b f := by
  let P := pushOpen p πZ U
  let act (W : V'.Opens) : P.obj W →ₗ[R] P.obj W :=
    let := Scheme.TwoAffineOpenCover.algebraOfHom (p ≫ πZ) (W ⊓ p ⁻¹ᵁ U)
    LinearMap.mulLeft R ((p.appLE U (W ⊓ p ⁻¹ᵁ U) inf_le_right).hom a)
  symm
  refine natural_d P P K' act ?_ b f
  intro W W' k x
  change Γ(V', W' ⊓ p ⁻¹ᵁ U) at x
  symm
  change (V'.presheaf.map (homOfLE (inf_le_inf_right (p ⁻¹ᵁ U) k)).op).hom
      ((p.appLE U (W' ⊓ p ⁻¹ᵁ U) inf_le_right).hom a * x) =
    (p.appLE U (W ⊓ p ⁻¹ᵁ U) inf_le_right).hom a *
      (V'.presheaf.map (homOfLE (inf_le_inf_right (p ⁻¹ᵁ U) k)).op).hom x
  rw [map_mul, ← CommRingCat.comp_apply, Scheme.Hom.appLE_map]

/-- Vertical differential as a morphism of presheaves. -/
def columnDifferential (b : ℕ) : Hom (columns p πZ K' b) (columns p πZ K' (b + 1)) where
  app U := relAltd p πZ K' U b
  app_smul U := relAltd_Γsmul p πZ K' U b
  naturality h := (relRes_comm p πZ K' h b).symm

instance ker_relAltd_modΓ (U : Z.Opens) (b : ℕ) :
    Module Γ(Z, U) ↥(LinearMap.ker (relAltd p πZ K' U b)) :=
  (ker (columnDifferential p πZ K' b)).moduleSections U

instance ker_relAltd_smul (U : Z.Opens) (b : ℕ) :
    SMul Γ(Z, U) ↥(LinearMap.ker (relAltd p πZ K' U b)) :=
  let := ker_relAltd_modΓ p πZ K' U b
  inferInstance

theorem relAltHB_Γsmul (U : Z.Opens) (b : ℕ) (a : Γ(Z, U))
    (x : let := Scheme.OrderedAffineCoverOf.moduleSections (p ≫ πZ)
      ↥(LinearMap.ker (relAltd p πZ K' U b)))
    (hx : x ∈ relAltHB p πZ K' U b) :
    a • x ∈ relAltHB p πZ K' U b := by
  cases b with
  | zero =>
    have eq := (Submodule.mem_bot R).mp hx
    rw [eq, smul_zero]
    exact Submodule.zero_mem _
  | succ i =>
    obtain ⟨y, hy⟩ := Submodule.mem_comap.mp hx
    exact Submodule.mem_comap.mpr ⟨a • y,
      (relAltd_Γsmul p πZ K' U i a y).trans (congrArg (a • ·) hy)⟩

instance relAltH_modΓ (U : Z.Opens) (b : ℕ) :
    Module Γ(Z, U) (relAltH p πZ K' U b) :=
  quotientModuleSections U (M := ker (columnDifferential p πZ K' b))
    (relAltHB p πZ K' U b) (relAltHB_Γsmul p πZ K' U b)

instance relAltH_smul (U : Z.Opens) (b : ℕ) :
    SMul Γ(Z, U) (relAltH p πZ K' U b) :=
  let := relAltH_modΓ p πZ K' U b
  inferInstance

instance relAltH_scalarTower (U : Z.Opens) (b : ℕ) :
    let := Scheme.OrderedAffineCoverOf.moduleSections πZ U
    IsScalarTower R Γ(Z, U) (relAltH p πZ K' U b) :=
  let := Scheme.OrderedAffineCoverOf.moduleSections πZ U
  ⟨fun r a => Quotient.ind fun x => congrArg Submodule.Quotient.mk
    (((ker (columnDifferential p πZ K' b)).isScalarTower U).smul_assoc r a x)⟩

/-- Restriction on relative cocycles. -/
def relResKer {U U' : Z.Opens} (h : U ≤ U') (b : ℕ) :
    LinearMap.ker (relAltd p πZ K' U' b) →ₗ[R] LinearMap.ker (relAltd p πZ K' U b) :=
  (ker (columnDifferential p πZ K' b)).res h

theorem relAltHB_res_le {U U' : Z.Opens} (h : U ≤ U') (b : ℕ) :
    let := Scheme.OrderedAffineCoverOf.moduleSections (p ≫ πZ)
    relAltHB p πZ K' U' b
      ≤ (relAltHB p πZ K' U b).comap
          (relResKer p πZ K' h b) := by
  let := Scheme.OrderedAffineCoverOf.moduleSections (p ≫ πZ)
  intro _
  rcases b with _ | b'
  · exact bot_le
  · rintro x ⟨y, hy⟩
    exact ⟨relRes p πZ K' h b' y,
      (LinearMap.congr_fun (relRes_comm p πZ K' h b') y).symm.trans
        (congrArg (relRes p πZ K' h (b' + 1)) hy)⟩

/-- Presheaf of relative Čech cohomology groups. -/
def relHPresheaf (b : ℕ) : OModulePresheaf πZ where
  obj U := relAltH p πZ K' U b
  module _ := inferInstance
  moduleSections U := relAltH_modΓ p πZ K' U b
  isScalarTower U := by
    let := Scheme.OrderedAffineCoverOf.moduleSections πZ U
    exact relAltH_scalarTower p πZ K' U b
  res h := Submodule.mapQ _ _ (relResKer p πZ K' h b) (relAltHB_res_le p πZ K' h b)
  res_smul h a z := z.inductionOn fun x => congrArg Submodule.Quotient.mk
    ((ker (columnDifferential p πZ K' b)).res_smul h a x)
  res_refl U := LinearMap.ext fun z => z.inductionOn fun x => congrArg Submodule.Quotient.mk
    (LinearMap.congr_fun ((ker (columnDifferential p πZ K' b)).res_refl U) x)
  res_comp h k := LinearMap.ext fun z => z.inductionOn fun x => congrArg Submodule.Quotient.mk
    (LinearMap.congr_fun ((ker (columnDifferential p πZ K' b)).res_comp h k) x)

end RelAlt

section E2Iso

variable {R : Type u} [CommRing R] {V' Z : Scheme.{u}}
variable (p : V' ⟶ Z) (πZ : Z ⟶ Spec (CommRingCat.of R))
variable (K : Scheme.OrderedAffineCover Z) (K' : Scheme.OrderedAffineCover V')

/-- The linear equivalence arranging bicomplex sections by horizontal index. -/
def biC_uncurry (a b : ℕ) :
    let := Scheme.OrderedAffineCoverOf.moduleSections (p ≫ πZ)
    biC p πZ K K' a b ≃ₗ[R]
      ∀ σ : K.Idx a,
        relAltC p πZ K' (K.inter σ) b :=
  let := Scheme.OrderedAffineCoverOf.moduleSections (p ≫ πZ)
  { toFun := fun f σ τ => f (σ, τ)
    invFun := fun g στ => g στ.1 στ.2
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }

/-- The linear equivalence arranging bicomplex sections by vertical index. -/
def biC_uncurry' (a b : ℕ) :
    let := Scheme.OrderedAffineCoverOf.moduleSections (p ≫ πZ)
    biC p πZ K K' a b ≃ₗ[R]
      ∀ τ : K'.Idx b,
        OModulePresheaf.cochain (pullOpen p πZ (K'.inter τ))
          K a :=
  let := Scheme.OrderedAffineCoverOf.moduleSections (p ≫ πZ)
  { toFun := fun f τ σ => f (σ, τ)
    invFun := fun g στ => g στ.2 στ.1
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }

/-- Evaluate the ordinary base differential at fixed source index. -/
def dH (a b : ℕ) : biC p πZ K K' a b →ₗ[R] biC p πZ K K' (a + 1) b :=
  (biC_uncurry' p πZ K K' (a + 1) b).symm.toLinearMap ∘ₗ
    (LinearMap.piMap fun τ : K'.Idx b => (pullOpen p πZ (K'.inter τ)).d K a) ∘ₗ
    (biC_uncurry' p πZ K K' a b).toLinearMap

/-- Evaluate the ordinary source differential at fixed base index. -/
def dV (a b : ℕ) : biC p πZ K K' a b →ₗ[R] biC p πZ K K' a (b + 1) :=
  (biC_uncurry p πZ K K' a (b + 1)).symm.toLinearMap ∘ₗ
    (LinearMap.piMap fun σ : K.Idx a => relAltd p πZ K' (K.inter σ) b) ∘ₗ
    (biC_uncurry p πZ K K' a b).toLinearMap

theorem dH_apply' (a b : ℕ) (f : biC p πZ K K' a b)
    (στ : BiIdx K K' (a + 1) b) :
    dH p πZ K K' a b f στ
      = ∑ j : Fin (a + 2), ((-1 : ℤ) ^ (j : ℕ)) •
          (V'.presheaf.map (homOfLE (inf_le_inf_left (K'.inter στ.2)
            ((Opens.map p.base).monotone (CechCochains.inter_le_omit K.U στ.1.val j)))).op).hom
            (f ⟨K.face στ.1 j, στ.2⟩) :=
  (pullOpen p πZ (K'.inter στ.2)).d_apply K a (fun σ => f (σ, στ.2)) στ.1

theorem dV_apply' (a b : ℕ) (f : biC p πZ K K' a b)
    (στ : BiIdx K K' a (b + 1)) :
    dV p πZ K K' a b f στ
      = ∑ j : Fin (b + 2), ((-1 : ℤ) ^ (j : ℕ)) •
          (V'.presheaf.map (homOfLE (inf_le_inf_right
            ((Opens.map p.base).obj (K.inter στ.1))
            (CechCochains.inter_le_omit K'.U στ.2.val j))).op).hom
            (f ⟨στ.1, K'.face στ.2 j⟩) :=
  relAltd_apply' p πZ K' (K.inter στ.1) b (fun τ => f (στ.1, τ)) στ.2

end E2Iso

end AlgebraicGeometry.OModulePresheaf.Leray

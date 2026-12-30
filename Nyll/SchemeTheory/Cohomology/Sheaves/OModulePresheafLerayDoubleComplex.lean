/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.Cohomology.Cech.OrderedAffineCoverCech
public import Nyll.SchemeTheory.Cohomology.Sheaves.OModulePresheafLerayBicomplex
public import Nyll.SchemeTheory.Cohomology.Sheaves.OModulePresheafHom
public import Nyll.SchemeTheory.Cohomology.Cech.OrderedAffineCoverOf
public import Nyll.SchemeTheory.Cohomology.Sheaves.DoubleComplex

import Nyll.SchemeTheory.HomologicalAlgebra.LinearCochainEquiv
import StacksFrontier.AlgebraicGeometry.Modules.AlternatingCechModuleBaseChange
import StacksFrontier.AlgebraicGeometry.CartierComplementDense.Basic

/-! # Leray rows and columns as ordinary Čech complexes -/

@[expose] public noncomputable section

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite

open Stacks.AlgebraicGeometry.CartierComplementDense (res_trans)

namespace AlgebraicGeometry.OModulePresheaf.Leray

section DblCpx

variable {R : Type u} [CommRing R] {V' Z : Scheme.{u}}
variable (p : V' ⟶ Z) (πZ : Z ⟶ Spec (CommRingCat.of R))
variable (K : Scheme.OrderedAffineCover Z) (K' : Scheme.OrderedAffineCover V')

theorem dV_sq (a b : ℕ) :
    dV p πZ K K' a (b + 1) ∘ₗ dV p πZ K K' a b = 0 := by
  refine LinearMap.ext fun x => funext fun t => ?_
  exact congrFun (CechCochains.ordD_ordD K'.U (pushOpen p πZ (K.inter t.1)).cechAb b
    (fun τ => x (t.1, τ))) t.2

theorem dH_sq (a b : ℕ) :
    dH p πZ K K' (a + 1) b ∘ₗ dH p πZ K K' a b = 0 := by
  refine LinearMap.ext fun x => funext fun t => ?_
  exact congrFun (CechCochains.ordD_ordD K.U (pullOpen p πZ (K'.inter t.2)).cechAb a
    (fun σ => x (σ, t.2))) t.1

theorem horizontalColumns (a b : ℕ) (x : biC p πZ K K' a b) :
    biC_uncurry p πZ K K' (a + 1) b (dH p πZ K K' a b x) =
      (columns p πZ K' b).d K a (biC_uncurry p πZ K K' a b x) := by
  funext σ τ
  change dH p πZ K K' a b x (σ, τ) =
    (columns p πZ K' b).d K a (biC_uncurry p πZ K K' a b x) σ τ
  erw [dH_apply', OModulePresheaf.d_apply]
  erw [Finset.sum_apply]
  exact Finset.sum_congr rfl fun j _ => rfl

private theorem verticalColumns (a b : ℕ) (x : biC p πZ K K' a b) :
    biC_uncurry p πZ K K' a (b + 1) (dV p πZ K K' a b x) =
      fun σ : K.Idx a => (columnDifferential p πZ K' b).app (K.inter σ)
        (biC_uncurry p πZ K K' a b x σ) := rfl

theorem dHV_comm (a b : ℕ) :
    dV p πZ K K' (a + 1) b ∘ₗ dH p πZ K K' a b =
      dH p πZ K K' a (b + 1) ∘ₗ dV p πZ K K' a b := by
  apply LinearMap.ext
  intro x
  apply (biC_uncurry p πZ K K' (a + 1) (b + 1)).injective
  simp only [LinearMap.comp_apply, verticalColumns, horizontalColumns]
  let T := columnDifferential p πZ K' b
  exact natural_d _ _ K T.app (fun h => T.naturality_apply h) a
    (biC_uncurry p πZ K K' a b x)

/-- The bounded double complex formed by horizontal and vertical Čech differentials. -/
def LerayDblCpx : DoubleComplex.Bounded R :=
  let := Scheme.OrderedAffineCoverOf.moduleSections (p ≫ πZ)
  { C := biC p πZ K K'
    dH := dH p πZ K K'
    dV := dV p πZ K K'
    dH_sq := dH_sq p πZ K K'
    dV_sq := dV_sq p πZ K K'
    dHV_comm := dHV_comm p πZ K K'
    N := max (Fintype.card K.ι) (Fintype.card K'.ι)
    hBound := biC_subsingleton p πZ K K' }

/-- Apply the restriction of the unit to every base chart. -/
def biAug (b : ℕ) : (unit (p ≫ πZ)).cochain K' b →ₗ[R] biC p πZ K K' 0 b :=
  (biC_uncurry p πZ K K' 0 b).symm.toLinearMap ∘ₗ
    LinearMap.pi fun σ : K.Idx 0 => LinearMap.piMap fun τ : K'.Idx b =>
      (unit (p ≫ πZ)).res (inf_le_left : K'.inter τ ⊓ p ⁻¹ᵁ K.inter σ ≤ K'.inter τ)

theorem biAug_apply (b : ℕ) (y : (OModulePresheaf.unit (p ≫ πZ)).cochain K' b) (στ : BiIdx K K' 0
    b) :
    biAug p πZ K K' b y στ
      = (V'.presheaf.map (homOfLE (inf_le_left : biOpen p K K' 0 b στ.1 στ.2 ≤ K'.inter
        στ.2)).op).hom (y στ.2) :=
  rfl

theorem dV_comp_biAug (b : ℕ) :
    (LerayDblCpx p πZ K K').dV 0 b ∘ₗ biAug p πZ K K' b
      = biAug p πZ K K' (b + 1) ∘ₗ (OModulePresheaf.unit (p ≫ πZ)).d K' b := by
  refine LinearMap.ext fun x => funext fun t => ?_
  let F := unit (p ≫ πZ)
  let G := pushOpen p πZ (K.inter t.1)
  let T (W : V'.Opens) : F.obj W →ₗ[R] G.obj W :=
    F.res (inf_le_left : W ⊓ p ⁻¹ᵁ K.inter t.1 ≤ W)
  have nat {W W' : V'.Opens} (h : W ≤ W') (y : F.obj W') :
      T W (F.res h y) = G.res h (T W' y) :=
    (F.res_res (inf_le_left : W ⊓ p ⁻¹ᵁ K.inter t.1 ≤ W) h y).trans
      (F.res_res (inf_le_inf_right (p ⁻¹ᵁ K.inter t.1) h) inf_le_left y).symm
  exact congrFun (natural_d F G K' T nat b x).symm t.2

end DblCpx

section RelAug

variable {R : Type u} [CommRing R] {V' Z : Scheme.{u}}
variable (p : V' ⟶ Z) (πZ : Z ⟶ Spec (CommRingCat.of R)) (K' : Scheme.OrderedAffineCover V') (U :
  Z.Opens)

/-- The augmentation from sections on a preimage open to relative Čech cochains. -/
def relAug :
    let := Scheme.OrderedAffineCoverOf.moduleSections (p ≫ πZ)
    (pullOpen p πZ (⊤ : V'.Opens)).obj U →ₗ[R] relAltC p πZ K' U 0 :=
  let := Scheme.OrderedAffineCoverOf.moduleSections (p ≫ πZ)
  LinearMap.pi fun _ => Scheme.OrderedAffineCoverOf.res (p ≫ πZ) (inf_le_inf_right _ le_top)

theorem relAug_apply (w : (pullOpen p πZ (⊤ : V'.Opens)).obj U) (τ : K'.Idx 0) :
    relAug p πZ K' U w τ
      = (V'.presheaf.map (homOfLE (inf_le_inf_right ((Opens.map p.base).obj U)
          (le_top : K'.inter τ ≤ ⊤))).op).hom w :=
  rfl

end RelAug

section RowCover

variable {R : Type u} [CommRing R] {V' Z : Scheme.{u}}
variable (p : V' ⟶ Z) (πZ : Z ⟶ Spec (CommRingCat.of R)) [IsSeparated πZ] [IsSeparated (p ≫ πZ)]
variable (K : Scheme.OrderedAffineCover Z) (K' : Scheme.OrderedAffineCover V')

/-- The affine cover of a vertical intersection induced by the base affine cover. -/
def rowCoverOf {q : ℕ} (τ : K'.Idx q) : V'.OrderedAffineCoverOf (K'.inter τ) :=
  rowCover p πZ K (Stacks.Cech.inter_isAffineOpen (p ≫ πZ) K'.U K'.isAffineOpen τ.val)

end RowCover

section IntersectionComparison

variable {R : Type u} [CommRing R] {X : Scheme.{u}} (π : X ⟶ Spec (.of R))
  {W : X.Opens} (L : X.OrderedAffineCoverOf W)
  (U : ∀ b, L.Idx b → X.Opens) (e : ∀ b (s : L.Idx b), L.inter s = U b s)

/-- Compare two descriptions of the same intersections by restriction. -/
def chartEquiv (b : ℕ) :
    let := Scheme.OrderedAffineCoverOf.moduleSections π
    (∀ s, Γ(X, U b s)) ≃ₗ[R] L.cochain b :=
  let := Scheme.OrderedAffineCoverOf.moduleSections π
  LinearEquiv.piCongrRight fun s => Scheme.OrderedAffineCoverOf.resEquivOfEq π (e b s)

/-- The restriction comparison is compatible with the face differential. -/
theorem chartEquiv_d (b : ℕ)
    (le : ∀ (s : L.Idx (b + 1)) (j : Fin (b + 2)), U (b + 1) s ≤ U b (L.face s j))
    (f : ∀ s, Γ(X, U b s)) (g : ∀ s, Γ(X, U (b + 1) s))
    (formula : ∀ s, g s = ∑ j : Fin (b + 2), ((-1 : ℤ) ^ (j : ℕ)) •
      (X.presheaf.map (homOfLE (le s j)).op).hom (f (L.face s j))) :
    let := Scheme.OrderedAffineCoverOf.moduleSections π
    chartEquiv π L U e (b + 1) g = L.d π b (chartEquiv π L U e b f) := by
  let := Scheme.OrderedAffineCoverOf.moduleSections π
  funext s
  change (X.presheaf.map (homOfLE (e (b + 1) s).le).op).hom (g s) = _
  rw [formula, map_sum, Scheme.OrderedAffineCoverOf.d_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_zsmul]
  apply congrArg (((-1 : ℤ) ^ (j : ℕ)) • ·)
  exact (res_trans (le s j) (e (b + 1) s).le (f (L.face s j))).trans
    (res_trans (e b (L.face s j)).le (CechCochains.inter_le_omit L.U s.val j)
      (f (L.face s j))).symm

end IntersectionComparison

section RestrictToPreimage

variable {R : Type u} [CommRing R] {V' Z : Scheme.{u}}
variable (p : V' ⟶ Z) (πZ : Z ⟶ Spec (CommRingCat.of R)) [IsSeparated πZ] (K' :
  Scheme.OrderedAffineCover V')

theorem inter_restrictToPreimage {U : Z.Opens} (hU : IsAffineOpen U) {b : ℕ}
    (τ : (restrictToPreimage p πZ K' hU).Idx b) :
    (restrictToPreimage p πZ K' hU).inter τ = K'.inter τ ⊓ (Opens.map p.base).obj U := by
  change (⨅ j, K'.U (τ.val j) ⊓ (Opens.map p.base).obj U) = (⨅ j, K'.U (τ.val j)) ⊓ (Opens.map
    p.base).obj U
  conv_rhs => rw [inf_comm, inf_iInf]
  exact iInf_congr fun _ => inf_comm _ _

variable {U : Z.Opens} (hU : IsAffineOpen U)

private def restrictToPreimageCochainEquiv (b : ℕ) :
    let := Scheme.OrderedAffineCoverOf.moduleSections (p ≫ πZ)
    relAltC p πZ K' U b ≃ₗ[R] (restrictToPreimage p πZ K' hU).cochain b :=
  chartEquiv (p ≫ πZ) (restrictToPreimage p πZ K' hU)
    (fun _ τ => K'.inter τ ⊓ p ⁻¹ᵁ U) (fun _ => inter_restrictToPreimage p πZ K' hU) b

private theorem restrictToPreimageCochainEquiv_comm (b : ℕ) :
    let := Scheme.OrderedAffineCoverOf.moduleSections (p ≫ πZ)
    (restrictToPreimageCochainEquiv p πZ K' hU (b + 1)).toLinearMap ∘ₗ relAltd p πZ K' U b =
      (restrictToPreimage p πZ K' hU).d (p ≫ πZ) b ∘ₗ
        (restrictToPreimageCochainEquiv p πZ K' hU b).toLinearMap :=
  let := Scheme.OrderedAffineCoverOf.moduleSections (p ≫ πZ)
  LinearMap.ext fun f => chartEquiv_d (p ≫ πZ) (restrictToPreimage p πZ K' hU)
    (fun _ τ => K'.inter τ ⊓ p ⁻¹ᵁ U) (fun _ => inter_restrictToPreimage p πZ K' hU) b
    (fun τ j => inf_le_inf_right _ (CechCochains.inter_le_omit K'.U τ.val j))
    f (relAltd p πZ K' U b f) (relAltd_apply' p πZ K' U b f)

private def restrictToPreimageCocycleEquiv (b : ℕ) :
    let := Scheme.OrderedAffineCoverOf.moduleSections (p ≫ πZ)
    LinearMap.ker (relAltd p πZ K' U b)
      ≃ₗ[R] LinearMap.ker ((restrictToPreimage p πZ K' hU).d (p ≫ πZ) b) :=
  let := Scheme.OrderedAffineCoverOf.moduleSections (p ≫ πZ)
  LinearEquiv.cochainKernelEquiv (relAltd p πZ K' U)
    ((restrictToPreimage p πZ K' hU).d (p ≫ πZ))
    (restrictToPreimageCochainEquiv p πZ K' hU)
    (fun q => LinearMap.congr_fun (restrictToPreimageCochainEquiv_comm p πZ K' hU q)) b

private theorem restrictToPreimageCocycleEquiv_map_boundaries (b : ℕ) :
    let := Scheme.OrderedAffineCoverOf.moduleSections (p ≫ πZ)
    (relAltHB p πZ K' U (b + 1)).map (restrictToPreimageCocycleEquiv p πZ K' hU (b +
      1)).toLinearMap =
      (LinearMap.range ((restrictToPreimage p πZ K' hU).d (p ≫ πZ) b)).comap
        (LinearMap.ker ((restrictToPreimage p πZ K' hU).d (p ≫ πZ) (b + 1))).subtype := by
  let := Scheme.OrderedAffineCoverOf.moduleSections (p ≫ πZ)
  exact LinearEquiv.cochain_map_boundaries (relAltd p πZ K' U)
    ((restrictToPreimage p πZ K' hU).d (p ≫ πZ))
    (restrictToPreimageCochainEquiv p πZ K' hU)
    (fun q => LinearMap.congr_fun (restrictToPreimageCochainEquiv_comm p πZ K' hU q)) b

end RestrictToPreimage

/-- Relative Leray cohomology on an affine open agrees with the preimage-cover Čech cohomology. -/
theorem nonempty_relHPresheaf_obj_equiv_of_isAffineOpen
    {R : Type u} [CommRing R] {V' Z : Scheme.{u}} (p : V' ⟶ Z) (πZ : Z ⟶ Spec (.of R))
      [IsSeparated πZ]
    (K' : V'.OrderedAffineCover) {U : Z.Opens} (hU : IsAffineOpen U) :
    Nonempty ((OModulePresheaf.Leray.relHPresheaf p πZ K' 0).obj U
        ≃ₗ[R] (OModulePresheaf.Leray.restrictToPreimage p πZ K' hU).H0 (p ≫ πZ)) ∧
      ∀ b : ℕ, Nonempty ((OModulePresheaf.Leray.relHPresheaf p πZ K' (b + 1)).obj U
        ≃ₗ[R] (OModulePresheaf.Leray.restrictToPreimage p πZ K' hU).HSucc (p ≫ πZ) b) := by
  let := Scheme.OrderedAffineCoverOf.moduleSections (p ≫ πZ)
  refine ⟨⟨(Submodule.quotEquivOfEqBot (relAltHB p πZ K' U 0) rfl).trans
    (restrictToPreimageCocycleEquiv p πZ K' hU 0)⟩, fun b => ?_⟩
  exact ⟨Submodule.Quotient.equiv _ _ (restrictToPreimageCocycleEquiv p πZ K' hU (b + 1))
    (restrictToPreimageCocycleEquiv_map_boundaries p πZ K' hU b)⟩

end AlgebraicGeometry.OModulePresheaf.Leray

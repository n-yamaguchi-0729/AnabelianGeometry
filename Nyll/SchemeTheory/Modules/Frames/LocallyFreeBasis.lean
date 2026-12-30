/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.Modules.LocallyFreeOfRank
public import Nyll.SchemeTheory.Modules.Invertible.Invertible
import Nyll.SchemeTheory.Modules.Frames.FrameBridge
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.FreeSectionsTuples
import StacksFrontier.AlgebraicGeometry.LimitDescentGlueing.Glueing

/-! # Local bases on all subopens

The natural Stacks equivalences on sections exhibit the tuple presheaf as
the underlying presheaf of a finite free sheaf. On a chart, transport the
coordinate basis to the strict restriction. Every smaller open is the image
of an open of the chart, so no change of scalars is needed.
-/

@[expose] public section

universe u

open CategoryTheory Opposite AlgebraicGeometry

noncomputable section

namespace AlgebraicCurves.Geometry.Sheaves.Proofs.Scheme_Modules_IsLocallyFreeOfRank_exists_basis

namespace PresheafOfModules

/-- Tuples of sections indexed by the basis. -/
def tuples (n : ℕ) : CommRingCat.{u} ⥤ Ab.{u} where
  obj A := AddCommGrpCat.of (Fin n → A)
  map {A B} f := AddCommGrpCat.ofHom (X := Fin n → A) (Y := Fin n → B)
    { toFun := fun x j => f (x j)
      map_zero' := funext fun _ => f.hom.map_zero
      map_add' := fun x y => funext fun i => f.hom.map_add (x i) (y i) }
  map_id _ := rfl
  map_comp _ _ := rfl

variable {C : Type*} [Category C] (R : Cᵒᵖ ⥤ CommRingCat.{u}) (n : ℕ)

/-- The finite power as an abelian presheaf. -/
def piPowAb : Cᵒᵖ ⥤ Ab.{u} := R ⋙ tuples n

scoped instance instModulePiPowAb (X : Cᵒᵖ) :
    Module ((R ⋙ forget₂ CommRingCat RingCat).obj X) ((piPowAb R n).obj X) :=
  inferInstanceAs (Module (R.obj X) (Fin n → R.obj X))

/-- The finite power with its module structure. -/
def piPow : PresheafOfModules.{u} (R ⋙ forget₂ CommRingCat RingCat) :=
  PresheafOfModules.ofPresheaf (R := R ⋙ forget₂ CommRingCat RingCat) (piPowAb R n)
    (fun {_ _} f a x => funext fun i => (R.map f).hom.map_mul a (x i))

lemma piPow_map_apply {X Y : Cᵒᵖ} (f : X ⟶ Y) (v : Fin n → R.obj X) (i : Fin n) :
    ((piPow R n).map f (show (piPow R n).obj X from v) : Fin n → R.obj Y) i = R.map f (v i) := rfl

lemma piPow_map_basisFun {X Y : Cᵒᵖ} (f : X ⟶ Y) (j : Fin n) :
    ((piPow R n).map f (show (piPow R n).obj X from Pi.basisFun (R.obj X) (Fin n) j) :
      Fin n → R.obj Y) = Pi.basisFun (R.obj Y) (Fin n) j := by
  funext i
  rw [piPow_map_apply, Pi.basisFun_apply, Pi.basisFun_apply, Pi.single_apply, Pi.single_apply]
  split
  · exact (R.map f).hom.map_one
  · exact (R.map f).hom.map_zero

end PresheafOfModules

namespace AlgebraicGeometry.Scheme.Modules

variable (X : Scheme.{u}) (n : ℕ)

/-- The presheaf of tuples underlying the finite power. -/
abbrev piPowPresheaf : X.PresheafOfModules := PresheafOfModules.piPow X.sheaf.obj n

/-- Coordinates identify tuples with sections of the free module. -/
def coordinates :
    piPowPresheaf X n ≅ (SheafOfModules.free.{u} (R := X.ringCatSheaf) (ULift.{u}
      (Fin n))).val := by
  refine _root_.PresheafOfModules.isoMk
    (fun U => (Stacks.SheafOfModules.freeSectionsCoeff (R := X.ringCatSheaf) n U).toModuleIso) ?_
  intro U V f
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  exact (Stacks.SheafOfModules.freeSectionsCoeff_naturality (R := X.ringCatSheaf) n f x).symm

lemma isSheaf_piPowPresheaf :
    Presheaf.IsSheaf (Opens.grothendieckTopology X)
      (piPowPresheaf X n).presheaf := by
  let e := (_root_.PresheafOfModules.toPresheaf X.ringCatSheaf.obj).mapIso (coordinates X n)
  exact (Presheaf.isSheaf_of_iso_iff e).mpr
    (SheafOfModules.free.{u} (R := X.ringCatSheaf) (ULift.{u} (Fin n))).isSheaf

/-- The module sheaf of tuples. -/
def _root_.AlgebraicGeometry.Scheme.Modules.piPow : X.Modules where
  val := piPowPresheaf X n
  isSheaf := isSheaf_piPowPresheaf X n

/-- A free module in the coordinates of its basis. -/
def freeIsoPiPow : SheafOfModules.free.{u} (ULift.{u} (Fin n)) ≅
    _root_.AlgebraicGeometry.Scheme.Modules.piPow X n :=
  (SheafOfModules.fullyFaithfulForget X.ringCatSheaf).preimageIso (coordinates X n).symm

end AlgebraicGeometry.Scheme.Modules

end AlgebraicCurves.Geometry.Sheaves.Proofs.Scheme_Modules_IsLocallyFreeOfRank_exists_basis

namespace AlgebraicGeometry.Scheme.Modules

open AlgebraicCurves.Geometry.Sheaves.Proofs.Scheme_Modules_IsLocallyFreeOfRank_exists_basis
open AlgebraicCurves.Geometry.Sheaves.Proofs
open Scheme_Modules_IsLocallyFreeOfRank_exists_basis.AlgebraicGeometry.Scheme.Modules
  (freeIsoPiPow)

variable {X : Scheme.{u}} {n : ℕ} {M : X.Modules}

theorem HasFreeModel.basisOnChart {V : X.Opens} (model : HasFreeModel n M V) :
    ∃ e : Fin n → Γ(M, V), ∀ (W : X.Opens) (hW : W ≤ V),
      ∃ b : Module.Basis (Fin n) Γ(X, W) Γ(M, W), ∀ i,
        b i = M.presheaf.map (homOfLE hW).op (e i) := by
  obtain ⟨c⟩ := model
  let chart : piPow V.toScheme n ≅ (FrameBridge.restrictFunctor' V).obj M :=
    (freeIsoPiPow V.toScheme n).symm ≪≫ c.symm ≪≫
      (FrameBridge.restrictFunctor'IsoPullback V).symm.app M
  let b (A : V.toScheme.Opens) :
      Module.Basis (Fin n) Γ(X, V.ι ''ᵁ A) Γ(M, V.ι ''ᵁ A) :=
    (Pi.basisFun Γ(X, V.ι ''ᵁ A) (Fin n)).map
      ((SheafOfModules.evaluation V.toScheme.ringCatSheaf (op A)).mapIso chart).toLinearEquiv
  let e (i : Fin n) := M.presheaf.map (homOfLE V.ι_image_top.ge).op (b ⊤ i)
  refine ⟨e, ?_⟩
  suffices images : ∀ (A : V.toScheme.Opens) (h : V.ι ''ᵁ A ≤ V), ∀ i,
      b A i = M.presheaf.map (homOfLE h).op (e i) by
    intro W hW
    suffices lift : ∀ (A : V.toScheme.Opens), V.ι ''ᵁ A = W →
        ∃ d : Module.Basis (Fin n) Γ(X, W) Γ(M, W), ∀ i,
          d i = M.presheaf.map (homOfLE hW).op (e i) from
      lift (V.ι ⁻¹ᵁ W) (AlgebraicGeometry.image_preimage_ι hW)
    intro A hx
    subst W
    exact ⟨b A, images A hW⟩
  intro A h i
  let j := (homOfLE (le_top : A ≤ ⊤)).op
  have eq := _root_.PresheafOfModules.naturality_apply chart.hom.val j
    (show (piPow V.toScheme n).val.obj (op ⊤) from Pi.basisFun Γ(V.toScheme, ⊤) (Fin n) i)
  have basisMap := PresheafOfModules.piPow_map_basisFun V.toScheme.sheaf.obj n j i
  refine Eq.trans ?_ (show M.presheaf.map
      (V.ι.opensFunctor.map j.unop).op (b ⊤ i) = M.presheaf.map (homOfLE h).op (e i) from ?_)
  · unfold b
    erw [Module.Basis.map_apply, Module.Basis.map_apply]
    erw [basisMap] at eq
    exact eq
  · unfold e
    rw [← M.presheaf.map_comp_apply]
    exact congrArg (fun k => M.presheaf.map k (b ⊤ i)) (Subsingleton.elim _ _)

theorem IsLocallyFreeOfRank.exists_basis (hM : IsLocallyFreeOfRank n M) (x : X) :
    ∃ (V : X.Opens), x ∈ V ∧ ∃ e : Fin n → Γ(M, V), ∀ (W : X.Opens) (hW : W ≤ V),
      ∃ b : Module.Basis (Fin n) Γ(X, W) Γ(M, W), ∀ i,
        b i = M.presheaf.map (homOfLE hW).op (e i) := by
  obtain ⟨V, hx, model⟩ := hM.exists_trivialization x
  exact ⟨V, hx, HasFreeModel.basisOnChart model⟩

theorem IsInvertible.exists_basis_one {L : X.Modules} (hL : IsInvertible L) (x : X) :
    ∃ (V : X.Opens), x ∈ V ∧ ∃ u : Γ(L, V), ∀ (W : X.Opens) (hW : W ≤ V),
      ∃ b : Module.Basis (Fin 1) Γ(X, W) Γ(L, W), b 0 = L.presheaf.map (homOfLE hW).op u := by
  obtain ⟨V, hx, e, he⟩ := ((isLocallyFreeOfRank_one_iff_isInvertible L).mpr hL).exists_basis x
  refine ⟨V, hx, e 0, fun W hW => ?_⟩
  obtain ⟨b, hb⟩ := he W hW
  exact ⟨b, hb 0⟩

end AlgebraicGeometry.Scheme.Modules

end

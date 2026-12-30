/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.Cohomology.Cech.OrderedAffineCoverCech
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import StacksFrontier.AlgebraicGeometry.Modules.AlternatingCechModuleFlat

public import Nyll.SchemeTheory.Cohomology.Cech.LinearConnectingMap

/-! # Maps and exact sequences on an indexed family of opens -/

@[expose] public noncomputable section

universe u

namespace AlgebraicGeometry

open CategoryTheory

variable {R : Type u} [CommRing R] {V : Scheme.{u}}

namespace Scheme.OrderedAffineCover

variable (π : V ⟶ Spec (.of R)) (K : V.OrderedAffineCover)

/-- Regard a Čech intersection as an affine chart. -/
abbrev affineInter [IsSeparated π] {i : ℕ} (s : K.Idx i) : V.affineOpens :=
  ⟨K.inter s, Stacks.Cech.inter_isAffineOpen π K.U K.isAffineOpen s.val⟩

end Scheme.OrderedAffineCover

namespace OModulePresheaf

variable {π : V ⟶ Spec (.of R)} {I : Type*}

/-- Maps on a family of charts, with compatibility for every inclusion in that family. -/
structure ChartMap (chart : I → V.Opens) (F G : OModulePresheaf π) where
  /-- The map on each chart. -/
  app (i : I) : F.obj (chart i) →ₗ[R] G.obj (chart i)
  /-- The components respect multiplication by local functions. -/
  app_smul (i : I) (r : Γ(V, chart i)) (x : F.obj (chart i)) : app i (r • x) = r • app i x
  /-- The components commute with restriction between charts. -/
  naturality {U U' : I} (h : chart U ≤ chart U') :
    app U ∘ₗ F.res h = G.res h ∘ₗ app U'

namespace ChartMap

variable {U : I → V.Opens} {F G H : OModulePresheaf π}

/-- The chart map as a linear map over the ring of local sections. -/
def localMap (f : ChartMap U F G) (i : I) : F.obj (U i) →ₗ[Γ(V, U i)] G.obj (U i) :=
  { toFun := f.app i
    map_add' := map_add (f.app i)
    map_smul' := f.app_smul i }

/-- The identity on every chart. -/
def identity (U : I → V.Opens) (F : OModulePresheaf π) : ChartMap U F F :=
  ⟨fun _ => LinearMap.id, fun _ _ _ => rfl, fun _ => rfl⟩

/-- Compose the maps on corresponding charts. -/
def compose (g : ChartMap U G H) (f : ChartMap U F G) : ChartMap U F H where
  app i := (g.app i).comp (f.app i)
  app_smul i := ((g.localMap i).comp (f.localMap i)).map_smul
  naturality {i j} h := LinearMap.ext fun x =>
    (congrArg (g.app i) (LinearMap.congr_fun (f.naturality (U := i) (U' := j) h) x)).trans
      (LinearMap.congr_fun (g.naturality (U := i) (U' := j) h) (f.app j x))

/-- Restrict a family of maps along a change of chart indices. -/
def reindex {J : Type*} (f : ChartMap U F G) (v : J → I) : ChartMap (U ∘ v) F G where
  app i := f.app (v i)
  app_smul i := f.app_smul (v i)
  naturality {i j} := f.naturality (U := v i) (U' := v j)

end ChartMap

/-- Morphisms on the full lattice of opens. -/
structure Hom (F G : OModulePresheaf π) extends ChartMap (fun U : V.Opens => U) F G where

/-- Morphisms on the affine basis. -/
structure AffHom (F G : OModulePresheaf π) extends ChartMap
  (fun U : V.affineOpens => U.val) F G where

/-- A pair of composable arrows which gives a short exact sequence on each chart. -/
structure ExactRows (U : I → V.Opens) (F G H : OModulePresheaf π) {A B : Type*}
    (left : A → ChartMap U F G) (right : B → ChartMap U G H) where
  /-- The inclusion in the sequence. -/
  inc : A
  /-- The projection in the sequence. -/
  proj : B
  /-- The inclusion is injective on each chart. -/
  injective (i : I) : Function.Injective ((left inc).app i)
  /-- The projection is surjective on each chart. -/
  surjective (i : I) : Function.Surjective ((right proj).app i)
  /-- The kernel of the projection equals the image of the inclusion. -/
  exact (i : I) : LinearMap.range ((left inc).app i) = LinearMap.ker ((right proj).app i)

/-- A short exact sequence on all opens. -/
structure SES (F₁ F₂ F₃ : OModulePresheaf π) extends
    ExactRows (fun U : V.Opens => U) F₁ F₂ F₃
      (fun f : Hom F₁ F₂ => f.toChartMap) (fun g : Hom F₂ F₃ => g.toChartMap) where

/-- A short exact sequence on affine opens. -/
structure AffSES (F₁ F₂ F₃ : OModulePresheaf π) extends
    ExactRows (fun U : V.affineOpens => U.val) F₁ F₂ F₃
      (fun f : AffHom F₁ F₂ => f.toChartMap) (fun g : AffHom F₂ F₃ => g.toChartMap) where

namespace Hom

variable {F G H : OModulePresheaf π}

/-- The induced linear map on sections of an open. -/
def appSections (φ : Hom F G) (U : V.Opens) : F.obj U →ₗ[Γ(V, U)] G.obj U :=
  φ.toChartMap.localMap U

@[simp] theorem appSections_apply (φ : Hom F G) (U : V.Opens) (x : F.obj U) :
    φ.appSections U x = φ.app U x := rfl

theorem naturality_apply (φ : Hom F G) {U U' : V.Opens} (h : U ≤ U') (x : F.obj U') :
    φ.app U (F.res h x) = G.res h (φ.app U' x) := LinearMap.congr_fun (φ.naturality h) x

variable (F) in
/-- The identity morphism on all opens. -/
protected def id : Hom F F := ⟨ChartMap.identity _ F⟩

/-- Composition of morphisms defined on all opens. -/
def comp (ψ : Hom G H) (φ : Hom F G) : Hom F H :=
  ⟨ψ.toChartMap.compose φ.toChartMap⟩

@[simp] theorem id_app (U : V.Opens) (x : F.obj U) : (Hom.id F).app U x = x := rfl
@[simp] theorem comp_app (ψ : Hom G H) (φ : Hom F G) (U : V.Opens) (x : F.obj U) :
    (ψ.comp φ).app U x = ψ.app U (φ.app U x) := rfl

/-- Restrict the morphism to affine opens. -/
def toAffHom (φ : Hom F G) : AffHom F G :=
  ⟨φ.toChartMap.reindex (fun U : V.affineOpens => U.val)⟩

@[simp] theorem toAffHom_app (φ : Hom F G) (U : V.affineOpens) : φ.toAffHom.app U = φ.app U.val :=
  rfl

end Hom

namespace AffHom

variable {F G H : OModulePresheaf π}

/-- The linear map on sections of an affine open. -/
def appSections (φ : AffHom F G) (U : V.affineOpens) : F.obj U.val →ₗ[Γ(V, U.val)] G.obj U.val :=
  φ.toChartMap.localMap U

@[simp] theorem appSections_apply (φ : AffHom F G) (U : V.affineOpens) (x : F.obj U.val) :
    φ.appSections U x = φ.app U x := rfl

theorem naturality_apply (φ : AffHom F G) {U U' : V.affineOpens} (h : U.val ≤
  U'.val) (x : F.obj U'.val) :
    φ.app U (F.res h x) = G.res h (φ.app U' x) := LinearMap.congr_fun (φ.naturality h) x

variable (F) in
/-- The identity morphism on affine opens. -/
protected def id : AffHom F F := ⟨ChartMap.identity _ F⟩

/-- Composition of morphisms on affine opens. -/
def comp (ψ : AffHom G H) (φ : AffHom F G) : AffHom F H :=
  ⟨ψ.toChartMap.compose φ.toChartMap⟩

@[simp] theorem id_app (U : V.affineOpens) (x : F.obj U.val) : (AffHom.id F).app U x = x := rfl
@[simp] theorem comp_app (ψ : AffHom G H) (φ : AffHom F G) (U : V.affineOpens) (x : F.obj U.val) :
    (ψ.comp φ).app U x = ψ.app U (φ.app U x) := rfl

end AffHom

/-- Restrict an exact sequence to the affine opens. -/
def SES.toAffSES {F₁ F₂ F₃ : OModulePresheaf π} (S : SES F₁ F₂ F₃) : AffSES F₁ F₂ F₃ :=
  ⟨⟨S.inc.toAffHom, S.proj.toAffHom, fun U => S.injective U.val,
    fun U => S.surjective U.val, fun U => S.exact U.val⟩⟩

section Cochains

variable [IsSeparated π] (K : V.OrderedAffineCover) {F G : OModulePresheaf π}

/-- The map on ordered Čech cochains induced by the chart maps. -/
def AffHom.cochainMap (φ : AffHom F G) (i : ℕ) : F.cochain K i →ₗ[R] G.cochain K i :=
  LinearMap.piMap fun s : K.Idx i => φ.app (K.affineInter π s)

theorem AffHom.cochainMap_apply (φ : AffHom F G) (i : ℕ) (f : F.cochain K i) (s : K.Idx i) :
    φ.cochainMap K i f s = φ.app (K.affineInter π s) (f s) := rfl

theorem AffHom.cochainMap_comp_d (φ : AffHom F G) (i : ℕ) :
    φ.cochainMap K (i + 1) ∘ₗ F.d K i = G.d K i ∘ₗ φ.cochainMap K i := by
  have face (s : K.Idx (i + 1)) (j : Fin (i + 2)) :=
    φ.naturality_apply (U := K.affineInter π s) (U' := K.affineInter π (K.face s j))
      (CechCochains.inter_le_omit K.U s.val j)
  refine LinearMap.ext fun x => funext fun s => ?_
  simp only [LinearMap.comp_apply, AffHom.cochainMap_apply, d_apply]
  erw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  erw [map_zsmul, face s j]
  rfl

/-- The induced map on cocycles. -/
def AffHom.kerMap (φ : AffHom F G) (i : ℕ) :
    LinearMap.ker (F.d K i) →ₗ[R] LinearMap.ker (G.d K i) :=
  LinearCech.cyclesMap (F.d K) (G.d K) (φ.cochainMap K) (φ.cochainMap_comp_d K) i

@[simp] theorem AffHom.kerMap_coe (φ : AffHom F G) (i : ℕ) (x : LinearMap.ker (F.d K i)) :
    (φ.kerMap K i x : G.cochain K i) = φ.cochainMap K i x := rfl

/-- The induced map on degree-zero cohomology. -/
abbrev AffHom.H0Map (φ : AffHom F G) : F.H0 K →ₗ[R] G.H0 K := φ.kerMap K 0

/-- The induced map on positive-degree cohomology. -/
def AffHom.HSuccMap (φ : AffHom F G) (i : ℕ) : F.HSucc K i →ₗ[R] G.HSucc K i :=
  LinearCech.nextMap (F.d K) (G.d K) (φ.cochainMap K) (φ.cochainMap_comp_d K) i

theorem AffHom.HSuccMap_mk (φ : AffHom F G) (i : ℕ) (x : LinearMap.ker (F.d K (i + 1))) :
    φ.HSuccMap K i (Submodule.Quotient.mk x) = Submodule.Quotient.mk (φ.kerMap K (i + 1) x) := rfl

end Cochains

section

variable {Z : Scheme.{u}} {ρ : Z ⟶ Spec (.of R)}

/-- A compatible choice of sections defines a morphism out of the unit by scalar action. -/
def scalarAction (F : OModulePresheaf ρ) (v : ∀ U, F.obj U)
    (hv : ∀ {U U'} (h : U ≤ U'), F.res h (v U') = v U) : Hom (unit ρ) F where
  app U :=
    let := Scheme.TwoAffineOpenCover.algebraOfHom ρ U
    { toFun := fun x => (show Γ(Z, U) from x) • v U
      map_add' := fun x y => add_smul (show Γ(Z, U) from x) y (v U)
      map_smul' := fun r x => smul_assoc r (show Γ(Z, U) from x) (v U) }
  app_smul U a x := mul_smul a (show Γ(Z, U) from x) (v U)
  naturality {_ U'} h := LinearMap.ext fun x =>
    ((F.res_smul h x (v U')).trans (congrArg
      ((Z.presheaf.map (homOfLE h).op).hom (show Γ(Z, U') from x) • ·) (hv h))).symm

end

end OModulePresheaf

end AlgebraicGeometry

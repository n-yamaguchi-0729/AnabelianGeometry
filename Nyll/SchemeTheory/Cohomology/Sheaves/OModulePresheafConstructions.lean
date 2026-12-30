/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.Cohomology.Sheaves.OModulePresheafHom
public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.AlgebraicGeometry.Properties
public import Mathlib.Data.Fintype.Lattice
import StacksFrontier.AlgebraicGeometry.Modules.AlternatingCechModuleBaseChange
public import StacksFrontier.AlgebraicGeometry.CartierComplementDense.Basic

/-!
Basic constructions on module presheaves, including kernels, cokernels, products and restrictions.
-/

@[expose] public section

noncomputable section

universe u

open Stacks.AlgebraicGeometry.CartierComplementDense (res_trans)

namespace AlgebraicGeometry

open CategoryTheory Opposite TopologicalSpace

variable {R : Type u} [CommRing R] {V : Scheme.{u}}

namespace Scheme.OrderedAffineCover

/-- The ordered affine cover pulled back along an affine morphism. -/
def preimage {Z : Scheme.{u}} (i : Z ⟶ V) [IsAffineHom i] (K : V.OrderedAffineCover) :
    Z.OrderedAffineCover where
  ι := K.ι
  U j := i ⁻¹ᵁ K.U j
  isAffineOpen j := (K.isAffineOpen j).preimage i
  iSup_eq_top := Scheme.Hom.iSup_preimage_eq_top i K.iSup_eq_top

@[simp] theorem preimage_U {Z : Scheme.{u}} (i : Z ⟶ V) [IsAffineHom i] (K :
  V.OrderedAffineCover) (j : K.ι) :
    (K.preimage i).U j = i ⁻¹ᵁ K.U j := rfl

/-- A finite intersection of charts pulls back to the intersection of the inverse images. -/
theorem preimage_inter {Z : Scheme.{u}} (i : Z ⟶ V) [IsAffineHom i]
    (K : V.OrderedAffineCover) {q : ℕ} (s : K.Idx q) :
    (K.preimage i).inter s = i ⁻¹ᵁ K.inter s :=
  Stacks.Cech.inter_eq_preimage i K.U (K.preimage i).U (Equiv.refl K.ι) (fun _ => rfl) s.val

end Scheme.OrderedAffineCover

namespace OModulePresheaf

variable {π : V ⟶ Spec (.of R)}

/-- The pointwise product of two module presheaves. -/
def prod (F G : OModulePresheaf π) : OModulePresheaf π where
  obj U := F.obj U × G.obj U
  module _ := inferInstance
  moduleSections U := Prod.instModule
  isScalarTower U := by
    let := Scheme.TwoAffineOpenCover.algebraOfHom π U
    exact ⟨fun r a x => Prod.ext (smul_assoc r a x.1) (smul_assoc r a x.2)⟩
  res h := (F.res h).prodMap (G.res h)
  res_smul h a x := Prod.ext (F.res_smul h a x.1) (G.res_smul h a x.2)
  res_refl U := LinearMap.ext fun x =>
    Prod.ext (F.res_refl_apply U x.1) (G.res_refl_apply U x.2)
  res_comp h k := LinearMap.ext fun x =>
    Prod.ext (F.res_res h k x.1).symm (G.res_res h k x.2).symm

/-- The projection from the product module presheaf to its first factor. -/
def fstHom (F G : OModulePresheaf π) : Hom (F.prod G) F where
  app _ := LinearMap.fst R _ _
  app_smul _ _ _ := rfl
  naturality _ := rfl

/-- The projection from the product module presheaf to its second factor. -/
def sndHom (F G : OModulePresheaf π) : Hom (F.prod G) G where
  app _ := LinearMap.snd R _ _
  app_smul _ _ _ := rfl
  naturality _ := rfl

@[simp] theorem prod_obj (F G : OModulePresheaf π) (U : V.Opens) : (F.prod G).obj U = (F.obj U ×
  G.obj U) := rfl
@[simp] theorem fstHom_app (F G : OModulePresheaf π) (U : V.Opens) (x : (F.prod G).obj U) :
  (F.fstHom G).app U x = x.1 := rfl
@[simp] theorem sndHom_app (F G : OModulePresheaf π) (U : V.Opens) (x : (F.prod G).obj U) :
  (F.sndHom G).app U x = x.2 := rfl

/-- Families of sections indexed by a fixed type. Restrict by evaluating at each index. -/
def families (F : OModulePresheaf π) (I : Type) : OModulePresheaf π where
  obj U := I → F.obj U
  module _ := inferInstance
  moduleSections _ := Pi.module _ _ _
  isScalarTower U :=
    let := Scheme.TwoAffineOpenCover.algebraOfHom π U
    ⟨fun r a x => funext fun j => (F.isScalarTower U).smul_assoc r a (x j)⟩
  res {_ U'} h := LinearMap.pi fun j =>
    F.res h ∘ₗ LinearMap.proj (R := R) (φ := fun _ : I => F.obj U') j
  res_smul h a x := funext fun j => F.res_smul h a (x j)
  res_refl U := LinearMap.ext fun x => funext fun j => F.res_refl_apply U (x j)
  res_comp h k := LinearMap.ext fun x => funext fun j => (F.res_res h k (x j)).symm

/-- The ordered family with precisely n entries. -/
def pow (F : OModulePresheaf π) (n : ℕ) : OModulePresheaf π := F.families (Fin n)

@[simp] theorem pow_obj (F : OModulePresheaf π) (n : ℕ) (U : V.Opens) : (F.pow n).obj U = (Fin n →
  F.obj U) := rfl
variable (π) in
/-- The zero module presheaf, with singleton sections on every open. -/
def zero : OModulePresheaf π where
  obj _ := PUnit.{u + 1}
  module _ := inferInstance
  moduleSections _ := inferInstance
  isScalarTower U := by
    let := Scheme.TwoAffineOpenCover.algebraOfHom π U
    exact ⟨fun _ _ _ => Subsingleton.elim _ _⟩
  res _ := 0
  res_smul _ _ _ := Subsingleton.elim _ _
  res_refl _ := Subsingleton.elim _ _
  res_comp _ _ := Subsingleton.elim _ _

instance (U : V.Opens) : Subsingleton ((zero π).obj U) := inferInstanceAs (Subsingleton PUnit.{u +
  1})

/-- Restrict the sections of F to intersections with the fixed open W₀. -/
def restrOpen (F : OModulePresheaf π) (W₀ : V.Opens) : OModulePresheaf π where
  obj U := F.obj (U ⊓ W₀)
  module _ := inferInstance
  moduleSections U := Module.compHom _ (V.presheaf.map (homOfLE (inf_le_left : U ⊓ W₀ ≤ U)).op).hom
  isScalarTower U := by
    let := Scheme.TwoAffineOpenCover.algebraOfHom π U
    let := Scheme.TwoAffineOpenCover.algebraOfHom π (U ⊓ W₀)
    let : Module Γ(V, U) (F.obj (U ⊓ W₀)) :=
      Module.compHom _ (V.presheaf.map (homOfLE (inf_le_left : U ⊓ W₀ ≤ U)).op).hom
    refine ⟨fun r a x => ?_⟩
    change (V.presheaf.map (homOfLE (inf_le_left : U ⊓ W₀ ≤ U)).op).hom (r • a) • x
      = r • ((V.presheaf.map (homOfLE (inf_le_left : U ⊓ W₀ ≤ U)).op).hom a • x)
    rw [Algebra.smul_def, map_mul, mul_smul,
      show (V.presheaf.map (homOfLE (inf_le_left : U ⊓ W₀ ≤ U)).op).hom (algebraMap R Γ(V, U) r)
        = algebraMap R Γ(V, U ⊓ W₀) r from (Scheme.TwoAffineOpenCover.restrictAlgHom π
          inf_le_left).commutes r,
      algebraMap_smul]
  res h := F.res (inf_le_inf_right W₀ h)
  res_smul {U U'} h a x := by
    change F.res _ ((V.presheaf.map (homOfLE (inf_le_left : U' ⊓ W₀ ≤ U')).op).hom a • x)
      = (V.presheaf.map (homOfLE (inf_le_left : U ⊓ W₀ ≤ U)).op).hom
          ((V.presheaf.map (homOfLE h).op).hom a) • F.res (inf_le_inf_right W₀ h) x
    rw [F.res_smul, res_trans, res_trans]
  res_refl U := F.res_refl (U ⊓ W₀)
  res_comp h h' := F.res_comp (inf_le_inf_right W₀ h) (inf_le_inf_right W₀ h')

@[simp] theorem restrOpen_obj (F : OModulePresheaf π) (W₀ U : V.Opens) : (F.restrOpen W₀).obj U =
  F.obj (U ⊓ W₀) := rfl
section KerImCoker

variable {F G : OModulePresheaf π} (φ : Hom F G)

/-- The module structure on a submodule stable under multiplication by local sections. -/
@[reducible] def submoduleSections (U : V.Opens) {M : OModulePresheaf π} (p : Submodule R (M.obj U))
    (hp : ∀ (a : Γ(V, U)) (x : M.obj U), x ∈ p → a • x ∈ p) : Module Γ(V, U) p :=
  letI : SMul Γ(V, U) p := ⟨fun a x => ⟨a • x.val, hp a x.val x.property⟩⟩
  Function.Injective.module Γ(V, U) ⟨⟨Subtype.val, rfl⟩, fun _ _ => rfl⟩ Subtype.val_injective
    (fun _ _ => rfl)

theorem range_smul_mem (U : V.Opens) (a : Γ(V, U)) (x : G.obj U) (hx : x ∈ LinearMap.range (φ.app
    U)) :
    a • x ∈ LinearMap.range (φ.app U) := by
  obtain ⟨s, rfl⟩ := hx; exact ⟨a • s, φ.app_smul U a s⟩

theorem ker_smul_mem (U : V.Opens) (a : Γ(V, U)) (x : F.obj U) (hx : x ∈ LinearMap.ker (φ.app U)) :
    a • x ∈ LinearMap.ker (φ.app U) :=
  LinearMap.mem_ker.mpr ((φ.app_smul U a x).trans (by rw [LinearMap.mem_ker.mp hx, smul_zero]))

/-- Form a subpresheaf from submodules which are stable under local scalars and restriction. -/
def subpresheaf (M : OModulePresheaf π) (N : ∀ U, Submodule R (M.obj U))
    (scalar : ∀ U (a : Γ(V, U)) (x : M.obj U), x ∈ N U → a • x ∈ N U)
    (restrict : ∀ {U W} (h : U ≤ W) (x : M.obj W), x ∈ N W → M.res h x ∈ N U) :
    OModulePresheaf π where
  obj U := N U
  module _ := inferInstance
  moduleSections U := submoduleSections U _ (scalar U)
  isScalarTower U :=
    let := Scheme.TwoAffineOpenCover.algebraOfHom π U
    let := submoduleSections U _ (scalar U)
    ⟨fun r a x => Subtype.ext ((M.isScalarTower U).smul_assoc r a x.val)⟩
  res h := (M.res h).restrict (restrict h)
  res_smul h a x := Subtype.ext (M.res_smul h a x.val)
  res_refl U := LinearMap.ext fun x => Subtype.ext (M.res_refl_apply U x.val)
  res_comp h k := LinearMap.ext fun x => Subtype.ext (M.res_res h k x.val).symm

/-- The sectionwise kernel is stable by naturality. -/
def ker : OModulePresheaf π :=
  subpresheaf F (fun U => LinearMap.ker (φ.app U)) (ker_smul_mem φ) fun h x hx =>
    LinearMap.mem_ker.mpr <| (φ.naturality_apply h x).trans
      ((congrArg (G.res h) (LinearMap.mem_ker.mp hx)).trans (map_zero _))

/-- Restricting a witness to image membership gives a witness on each smaller open. -/
def im : OModulePresheaf π :=
  subpresheaf G (fun U => LinearMap.range (φ.app U)) (range_smul_mem φ) fun h x hx => by
    obtain ⟨y, rfl⟩ := hx
    exact ⟨F.res h y, φ.naturality_apply h y⟩

/-- The quotient by a submodule stable under local scalars carries the usual quotient action
of the ring of sections. -/
@[reducible] def quotientModuleSections (U : V.Opens) {M : OModulePresheaf π}
    (P : Submodule R (M.obj U))
    (hP : ∀ (a : Γ(V, U)) (x : M.obj U), x ∈ P → a • x ∈ P) :
    Module Γ(V, U) (M.obj U ⧸ P) :=
  let Q : Submodule Γ(V, U) (M.obj U) :=
    { carrier := P
      zero_mem' := P.zero_mem
      add_mem' := P.add_mem
      smul_mem' a x hx := hP a x hx }
  (inferInstance : Module Γ(V, U) (M.obj U ⧸ Q))

/-- The local-sections module structure on the pointwise quotient by the image of φ. -/
@[reducible] def cokerModuleSections (U : V.Opens) :
    Module Γ(V, U) (G.obj U ⧸ LinearMap.range (φ.app U)) :=
  quotientModuleSections U (M := G) _ (range_smul_mem φ U)

/-- Descend the section maps of a presheaf through a family of stable submodules.
The stability conditions are the same ones needed to form a subpresheaf. -/
def quotientBy (M : OModulePresheaf π) (N : ∀ U, Submodule R (M.obj U))
    (scalar : ∀ U (a : Γ(V, U)) (x : M.obj U), x ∈ N U → a • x ∈ N U)
    (restrict : ∀ {U W} (h : U ≤ W) (x : M.obj W), x ∈ N W → M.res h x ∈ N U) :
    OModulePresheaf π where
  obj U := M.obj U ⧸ N U
  module _ := inferInstance
  moduleSections U := quotientModuleSections U (M := M) (N U) (scalar U)
  isScalarTower U := by
    let := Scheme.TwoAffineOpenCover.algebraOfHom π U
    let := quotientModuleSections U (M := M) (N U) (scalar U)
    refine ⟨fun r a z => ?_⟩
    obtain ⟨x, rfl⟩ := (N U).mkQ_surjective z
    exact congrArg (N U).mkQ ((M.isScalarTower U).smul_assoc r a x)
  res {U W} h := (N W).mapQ (N U) (M.res h) fun x hx => restrict h x hx
  res_smul {U W} h a z := by
    obtain ⟨x, rfl⟩ := (N W).mkQ_surjective z
    exact congrArg (N U).mkQ (M.res_smul h a x)
  res_refl U := by
    refine LinearMap.ext fun z => ?_
    obtain ⟨x, rfl⟩ := (N U).mkQ_surjective z
    exact congrArg (N U).mkQ (M.res_refl_apply U x)
  res_comp {U W T} h k := by
    refine LinearMap.ext fun z => ?_
    obtain ⟨x, rfl⟩ := (N T).mkQ_surjective z
    exact congrArg (N U).mkQ (M.res_res h k x).symm

/-- Naturality carries representatives in the image to representatives in the image. -/
def coker : OModulePresheaf π :=
  quotientBy G (fun U => LinearMap.range (φ.app U)) (range_smul_mem φ)
    fun h _ ⟨x, hx⟩ => ⟨F.res h x, (φ.naturality_apply h x).trans (congrArg (G.res h) hx)⟩

@[simp] theorem ker_obj (U : V.Opens) : (ker φ).obj U = LinearMap.ker (φ.app U) := rfl
@[simp] theorem im_obj (U : V.Opens) : (im φ).obj U = LinearMap.range (φ.app U) := rfl
@[simp] theorem coker_obj (U : V.Opens) : (coker φ).obj U = (G.obj U ⧸ LinearMap.range (φ.app U))
  := rfl
theorem coker_res_mk {U U' : V.Opens} (h : U ≤ U') (x : G.obj U') :
    (coker φ).res h (Submodule.Quotient.mk x) = Submodule.Quotient.mk (G.res h x) := rfl
/-- The short exact sequence from the kernel of φ through F to the image of φ. -/
def kerImSES : SES (ker φ) F (im φ) where
  inc :=
    { app := fun U => (LinearMap.ker (φ.app U)).subtype,
      app_smul := fun _ _ _ => rfl,
      naturality := fun _ => rfl }
  proj := { app := fun U => (φ.app U).rangeRestrict
            app_smul := fun U a x => Subtype.ext (φ.app_smul U a x)
            naturality := fun h => LinearMap.ext fun x => Subtype.ext (φ.naturality_apply h x) }
  injective _ := Subtype.val_injective
  surjective U := LinearMap.surjective_rangeRestrict (φ.app U)
  exact U := (Submodule.range_subtype _).trans (LinearMap.ker_rangeRestrict (φ.app U)).symm

/-- The short exact sequence from the image of φ through G to the cokernel of φ. -/
def imCokerSES : SES (im φ) G (coker φ) where
  inc :=
    { app := fun U => (LinearMap.range (φ.app U)).subtype,
      app_smul := fun _ _ _ => rfl,
      naturality := fun _ => rfl }
  proj :=
    { app := fun U => (LinearMap.range (φ.app U)).mkQ,
      app_smul := fun _ _ _ => rfl,
      naturality := fun _ => rfl }
  injective _ := Subtype.val_injective
  surjective _ := Submodule.Quotient.mk_surjective _
  exact _ := (Submodule.range_subtype _).trans (Submodule.ker_mkQ _).symm

/-- An injection into a presheaf presents the cokernel by a short exact sequence. -/
def cokernelSequence (mono : ∀ U, Function.Injective (φ.app U)) : SES F G (coker φ) where
  inc := φ
  proj := (imCokerSES φ).proj
  injective := mono
  surjective := (imCokerSES φ).surjective
  exact U := (Submodule.ker_mkQ (LinearMap.range (φ.app U))).symm

end KerImCoker

section Pushforward

variable {Z : Scheme.{u}} (i : Z ⟶ V)

theorem appLE_algebraMap (U : V.Opens) (r : R) :
    letI := Scheme.TwoAffineOpenCover.algebraOfHom π U
    letI := Scheme.TwoAffineOpenCover.algebraOfHom (i ≫ π) (i ⁻¹ᵁ U)
    (i.appLE U (i ⁻¹ᵁ U) le_rfl).hom (algebraMap R Γ(V, U) r) = algebraMap R Γ(Z, i ⁻¹ᵁ U) r := by
  change (i.appLE U (i ⁻¹ᵁ U) le_rfl).hom ((π.appLE ⊤ U le_top).hom _) = ((i ≫ π).appLE ⊤ (i ⁻¹ᵁ
    U) le_top).hom _
  rw [← CommRingCat.comp_apply]
  erw [Scheme.Hom.appLE_comp_appLE]

variable (π) in
/-- Push a module presheaf forward by evaluating its sections on inverse images of opens. -/
def pushforward (H : OModulePresheaf (i ≫ π)) : OModulePresheaf π where
  obj U := H.obj (i ⁻¹ᵁ U)
  module _ := inferInstance
  moduleSections U := Module.compHom _ (i.appLE U (i ⁻¹ᵁ U) le_rfl).hom
  isScalarTower U := by
    let := Scheme.TwoAffineOpenCover.algebraOfHom π U
    let := Scheme.TwoAffineOpenCover.algebraOfHom (i ≫ π) (i ⁻¹ᵁ U)
    let : Module Γ(V, U) (H.obj (i ⁻¹ᵁ U)) := Module.compHom _ (i.appLE U (i ⁻¹ᵁ U) le_rfl).hom
    refine ⟨fun r a x => ?_⟩
    change (i.appLE U (i ⁻¹ᵁ U) le_rfl).hom (r • a) • x = r • ((i.appLE U (i ⁻¹ᵁ U) le_rfl).hom a
      • x)
    rw [Algebra.smul_def, map_mul, mul_smul, appLE_algebraMap, algebraMap_smul]
  res h := H.res ((Opens.map i.base).monotone h)
  res_smul {U U'} h a x := by
    change H.res _ ((i.appLE U' (i ⁻¹ᵁ U') le_rfl).hom a • x)
      = (i.appLE U (i ⁻¹ᵁ U) le_rfl).hom ((V.presheaf.map (homOfLE h).op).hom a) • H.res
        ((Opens.map i.base).monotone h) x
    rw [H.res_smul, ← CommRingCat.comp_apply, ← CommRingCat.comp_apply (f := V.presheaf.map _),
      Scheme.Hom.appLE_map, Scheme.Hom.map_appLE]
  res_refl U := H.res_refl (i ⁻¹ᵁ U)
  res_comp h h' := H.res_comp ((Opens.map i.base).monotone h) ((Opens.map i.base).monotone h')

@[simp] theorem pushforward_obj (H : OModulePresheaf (i ≫ π)) (U : V.Opens) : (pushforward π i
  H).obj U = H.obj (i ⁻¹ᵁ U) := rfl
theorem pushforward_res (H : OModulePresheaf (i ≫ π)) {U U' : V.Opens} (h : U ≤ U') :
    (pushforward π i H).res h = H.res ((Opens.map i.base).monotone h) := rfl
theorem pushforward_smul (H : OModulePresheaf (i ≫ π)) (U : V.Opens) (a : Γ(V, U)) (x : H.obj (i
    ⁻¹ᵁ U)) :
    (a • (show (pushforward π i H).obj U from x)) = (show (pushforward π i H).obj U from (i.appLE
      U (i ⁻¹ᵁ U) le_rfl).hom a • x) := rfl

variable (π) in
/-- The pushforward of the unit module presheaf along i. -/
abbrev pushforwardUnit : OModulePresheaf π := pushforward π i (unit (i ≫ π))

end Pushforward

section PushforwardCech

variable {Z : Scheme.{u}} (i : Z ⟶ V) [IsAffineHom i]
variable (H : OModulePresheaf (i ≫ π)) (K : V.OrderedAffineCover)

/-- Restriction identifies sections over equal opens. -/
def resEquivOfEq {U U' : Z.Opens} (h : U = U') : H.obj U ≃ₗ[R] H.obj U' where
  toFun := H.res h.ge
  invFun := H.res h.le
  map_add' := map_add _
  map_smul' := map_smul _
  left_inv x := (H.res_res h.le h.ge x).trans (H.res_refl_apply _ x)
  right_inv x := (H.res_res h.ge h.le x).trans (H.res_refl_apply _ x)

omit [IsAffineHom i] in
private theorem signed_restriction {U W : Z.Opens} {U' W' : V.Opens}
    (e : U = i ⁻¹ᵁ U') (e' : W = i ⁻¹ᵁ W') (h : U ≤ W) (h' : U' ≤ W')
    (z : ℤ) (x : H.obj W) :
    resEquivOfEq i H e (z • H.res h x) =
      z • (pushforward π i H).res h' (resEquivOfEq i H e' x) := by
  change H.res e.ge (z • H.res h x) =
    z • H.res ((Opens.map i.base).monotone h') (H.res e'.ge x)
  rw [map_zsmul, H.res_res, H.res_res]

/-- Cochains of the direct image are cochains on the inverse-image cover. -/
def pushforwardCochainEquiv (q : ℕ) :
    H.cochain (K.preimage i) q ≃ₗ[R] (pushforward π i H).cochain K q :=
  @LinearEquiv.piCongrRight R (K.Idx q) _
    (fun s => H.obj ((K.preimage i).inter s)) (fun s => H.obj (i ⁻¹ᵁ K.inter s))
    (fun _ => (H.addCommGroup _).toAddCommMonoid) (fun _ => H.module _)
    (fun _ => (H.addCommGroup _).toAddCommMonoid) (fun _ => H.module _)
    (fun s => resEquivOfEq i H (K.preimage_inter i s))

/-- The direct-image cochain equivalence commutes with restriction differentials. -/
theorem pushforwardCochainEquiv_d (q : ℕ) (x : H.cochain (K.preimage i) q) :
    pushforwardCochainEquiv i H K (q + 1) (H.d (K.preimage i) q x) =
      (pushforward π i H).d K q (pushforwardCochainEquiv i H K q x) := by
  funext s
  change resEquivOfEq i H (K.preimage_inter i s) (H.d (K.preimage i) q x s) =
    (pushforward π i H).d K q _ s
  erw [OModulePresheaf.d_apply, OModulePresheaf.d_apply, map_sum]
  exact Finset.sum_congr rfl fun j _ => signed_restriction i H (K.preimage_inter i s)
    (K.preimage_inter i (K.face s j)) (CechCochains.inter_le_omit (K.preimage i).U s.val j)
    (CechCochains.inter_le_omit K.U s.val j) ((-1 : ℤ) ^ j.val) (x (K.face s j))

/-- Finiteness for an affine direct image is finiteness on the inverse-image cover. -/
theorem cechFinite_pushforward_iff :
    (pushforward π i H).CechFinite K ↔ H.CechFinite (K.preimage i) :=
  (cechFinite_iff_of_cochain_equiv H (pushforward π i H) (K.preimage i) K
    (pushforwardCochainEquiv i H K) (pushforwardCochainEquiv_d i H K)).symm

end PushforwardCech

section AffHoms

variable (F : OModulePresheaf π)

/-- The zero map on every affine open is natural for any two presheaves. -/
def affineZero (G : OModulePresheaf π) : AffHom F G where
  app _ := 0
  app_smul _ a _ := (smul_zero a).symm
  naturality _ := by rw [LinearMap.zero_comp, LinearMap.comp_zero]

/-- Unique map out of the zero presheaf. -/
def AffHom.zeroFrom : AffHom (zero π) F := affineZero (zero π) F

/-- Unique map into the zero presheaf. -/
def AffHom.zeroTo : AffHom F (zero π) := affineZero F (zero π)

/-- The affine short exact sequence with zero kernel and identity projection on F. -/
def AffSES.zeroLeft : AffSES (zero π) F F where
  inc := AffHom.zeroFrom F
  proj := AffHom.id F
  injective _ := fun _ _ _ => Subsingleton.elim _ _
  surjective _ := Function.surjective_id
  exact U := by
    change LinearMap.range (0 : (zero π).obj U.val →ₗ[R] F.obj U.val) =
      LinearMap.ker LinearMap.id
    rw [LinearMap.range_zero, LinearMap.ker_id]

/-- Evaluation at the unique coordinate of the first power of F. -/
def AffHom.powOne : AffHom (F.pow 1) F where
  app U := LinearMap.proj (R := R) (φ := fun _ : Fin 1 => F.obj U.val) 0
  app_smul _ _ _ := rfl
  naturality _ := rfl

/-- The affine short exact sequence identifying the first power of F with F. -/
def AffSES.powOne : AffSES (F.pow 1) F (zero π) where
  inc := AffHom.powOne F
  proj := AffHom.zeroTo F
  injective _ := fun f g h => funext fun j => Fin.fin_one_eq_zero j ▸ h
  surjective _ := fun x => ⟨0, Subsingleton.elim _ _⟩
  exact U := by
    apply le_antisymm
    · exact fun x _ => LinearMap.mem_ker.mpr (Subsingleton.elim _ _)
    · exact fun x _ => ⟨fun _ => x, rfl⟩

end AffHoms

/-- Lift a section through the affine surjection to clear denominators.
For a section restricting to zero, subtract a lift from the first term before
applying the torsion criterion to the middle term. -/
theorem isQuasicoherent_of_affine_exact {F G H : OModulePresheaf π}
    (ι : AffHom F G) (p : AffHom G H) (hs : ∀ U, Function.Surjective (p.app U))
    (he : ∀ U, LinearMap.range (ι.app U) = LinearMap.ker (p.app U))
    (hF : F.IsQuasicoherent) (hG : G.IsQuasicoherent) : H.IsQuasicoherent := fun U f => by
  let W : V.affineOpens := ⟨V.basicOpen f, U.property.basicOpen f⟩
  have leBasic : W.val ≤ U.val := V.basicOpen_le f
  have hp := p.naturality_apply (U := W) (U' := U) leBasic
  have hι := ι.naturality_apply (U := W) (U' := U) leBasic
  refine ⟨?_, ?_⟩
  · intro x
    obtain ⟨x', rfl⟩ := hs W x
    obtain ⟨n, y, hy⟩ := (hG U f).1 x'
    exact ⟨n, p.app U y, (hp y).symm.trans
      ((congrArg (p.app W) hy).trans (p.app_smul W _ _))⟩
  · intro y hy
    obtain ⟨y', rfl⟩ := hs U y
    have lift : ∃ z, ι.app W z = G.res leBasic y' := by
      apply LinearMap.mem_range.mp
      rw [he W, LinearMap.mem_ker, hp]
      exact hy
    obtain ⟨z, hz⟩ := lift
    obtain ⟨n, w, hw⟩ := (hF U f).1 z
    let t := (f ^ n : Γ(V, U.val)) • y' - ι.app U w
    have ht : G.res leBasic t = 0 := by
      dsimp only [t]
      rw [map_sub, sub_eq_zero, G.res_smul, ← hz, ← ι.app_smul W, ← hw, hι]
    have pt : p.app U t = (f ^ n : Γ(V, U.val)) • p.app U y' := by
      have vanish : p.app U (ι.app U w) = 0 := by
        rw [← LinearMap.mem_ker, ← he U]
        exact ⟨w, rfl⟩
      dsimp only [t]
      rw [map_sub, vanish, sub_zero, p.app_smul]
    obtain ⟨m, hm⟩ := (hG U f).2 t ht
    refine ⟨m + n, ?_⟩
    rw [pow_add, mul_smul, ← pt, ← p.app_smul, hm, map_zero]

/--
An integral support piece, its pushed-forward module presheaf, and an exact sequence with smaller
supported quotient.
-/
structure DevissageStep (F : OModulePresheaf π) (Y : Closeds V) where
  /-- The closed integral support piece selected inside Y. -/
  Z₀ : Closeds V
  /-- The subscheme defined by the vanishing ideal of Z₀ is integral. -/
  isIntegral : IsIntegral (Scheme.IdealSheafData.vanishingIdeal Z₀).subscheme
  /-- The selected support piece is contained in Y. -/
  Z₀_le : Z₀ ≤ Y
  /-- The selected support piece is nonempty. -/
  Z₀_nonempty : (Z₀ : Set V).Nonempty
  /-- The module presheaf on the selected integral subscheme. -/
  H : OModulePresheaf ((Scheme.IdealSheafData.vanishingIdeal Z₀).subschemeι ≫ π)
  /-- The pushforward of H is coherent. -/
  isCoherent_pushforward : (pushforward π (Scheme.IdealSheafData.vanishingIdeal Z₀).subschemeι
    H).IsCoherent
  /-- The pushforward of H is quasicoherent. -/
  isQuasicoherent_pushforward : (pushforward π (Scheme.IdealSheafData.vanishingIdeal
    Z₀).subschemeι H).IsQuasicoherent
  /-- The pushforward of H is supported inside Z₀. -/
  supportedIn_pushforward : (pushforward π (Scheme.IdealSheafData.vanishingIdeal Z₀).subschemeι
    H).SupportedIn Z₀
  /-- The quotient module presheaf in the dévissage sequence. -/
  G₃ : OModulePresheaf π
  /-- The affine short exact sequence from the pushforward of H through F to G₃. -/
  ses : AffSES (pushforward π (Scheme.IdealSheafData.vanishingIdeal Z₀).subschemeι H) F G₃
  /-- A strictly smaller closed set supporting the quotient. -/
  Z₁ : Closeds V
  /-- The closed support of the quotient is strictly smaller than Y. -/
  Z₁_lt : Z₁ < Y
  /-- The quotient module presheaf is coherent. -/
  isCoherent_G₃ : G₃.IsCoherent
  /-- The quotient module presheaf is quasicoherent. -/
  isQuasicoherent_G₃ : G₃.IsQuasicoherent
  /-- The quotient module presheaf is supported inside Z₁. -/
  supportedIn_G₃ : G₃.SupportedIn Z₁

/--
The existence of a dévissage step for each coherent quasicoherent presheaf annihilated by its
nonempty support ideal.
-/
def HasDevissageStep : Prop :=
  ∀ {R : Type u} [CommRing R] [IsNoetherianRing R] {V : Scheme.{u}} (π : V ⟶ Spec (.of R))
    [IsSeparated π]
    [IsNoetherian V] (F : OModulePresheaf π) (_ : F.IsCoherent) (_ : F.IsQuasicoherent) (Y :
      Closeds V)
    (_ : (Y : Set V).Nonempty) (_ : F.SupportedIn Y)
    (_ : ∀ U : V.affineOpens, ∀ a ∈ (Scheme.IdealSheafData.vanishingIdeal Y).ideal U, ∀ x : F.obj
      U.val, a • x = 0),
    Nonempty (F.DevissageStep Y)

end OModulePresheaf

end AlgebraicGeometry

end

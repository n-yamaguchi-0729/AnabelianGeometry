/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.Modules.Tensor.TensorSections
public import StacksFrontier.Topology.Sheaves.Glueing.OModuleEquivalence

/-! # Gluing rank-one modules by their chart coordinates

A section of a line has coordinate xᵢ = uᵢⱼ xⱼ. Thus the comparison
from chart i to chart j in the Stacks gluing datum uses uⱼᵢ.
The comparison with a chart sends its local frame to one.
-/

@[expose] public section

noncomputable section

open CategoryTheory MonoidalCategory Opposite

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} {ι : Type u}

namespace GlueOfCocycle

/-- Restrict a regular function to a smaller open. -/
abbrev rO {A B : X.Opens} (h : B ≤ A) : Γ(X, A) →+* Γ(X, B) :=
  (X.presheaf.map (homOfLE h).op).hom

theorem rO_rO {A B C : X.Opens} (hBA : B ≤ A) (hCB : C ≤ B) (g : Γ(X, A)) :
    rO hCB (rO hBA g) = rO (hCB.trans hBA) g :=
  TopCat.Sheaf.map_homOfLE_op_map_homOfLE_op_apply X.ringCatSheaf.obj hBA hCB g

theorem rO_irrel {A B : X.Opens} (h h' : B ≤ A) (g : Γ(X, A)) : rO h g = rO h' g := rfl

theorem rO_refl {A : X.Opens} (g : Γ(X, A)) : rO (le_refl A) g = g :=
  TopCat.Sheaf.map_homOfLE_op_refl_apply X.ringCatSheaf.obj le_rfl g

theorem rO_rO_self {A B : X.Opens} (h : B ≤ A) (h' : A ≤ B) (g : Γ(X, B)) : rO h (rO h' g) = g :=
  (rO_rO h' h g).trans (rO_refl g)

theorem rO_bijective_of_le_le {A B : X.Opens} (h : B ≤ A) (h' : A ≤ B) :
    Function.Bijective (rO h) := by
  obtain rfl := le_antisymm h h'
  rw [show ⇑(rO h) = id from funext fun x => rO_refl x]
  exact Function.bijective_id

end GlueOfCocycle

open GlueOfCocycle

/-- Change of coordinates from j to i on an arbitrary family of opens. -/
structure UnitCocycle (U : ι → X.Opens) where
  /-- Transition units on pairwise intersections. -/
  u : (i j : ι) → Γ(X, U i ⊓ U j)
  /-- The transition from a chart to itself is the identity. -/
  refl (i : ι) : u i i = 1
  /-- Transition functions compose on triple intersections. -/
  cocycle (i j k : ι) :
    rO (inf_le_left : U i ⊓ U j ⊓ U k ≤ U i ⊓ U j) (u i j) *
        rO (le_inf (inf_le_left.trans inf_le_right) inf_le_right) (u j k) =
      rO (le_inf (inf_le_left.trans inf_le_left) inf_le_right) (u i k)

variable {U : ι → X.Opens}

namespace UnitCocycle

variable (c : UnitCocycle U)

theorem cocycle_le (i j k : ι) {W : X.Opens} (hij : W ≤ U i ⊓ U j) (hjk : W ≤ U j ⊓ U k) (hik : W
  ≤ U i ⊓ U k) :
    rO hij (c.u i j) * rO hjk (c.u j k) = rO hik (c.u i k) := by
  let a := le_inf hij (hjk.trans inf_le_right)
  simpa only [map_mul, rO_rO] using congrArg (rO a) (c.cocycle i j k)

theorem mul_symm (i j : ι) :
    c.u i j * rO (le_of_eq (inf_comm (U i) (U j)) : U i ⊓ U j ≤ U j ⊓ U i) (c.u j i) = 1 := by
  simpa only [rO_refl, c.refl, map_one] using
    c.cocycle_le i j i le_rfl (inf_comm (U i) (U j)).le (le_inf inf_le_left inf_le_left)

theorem isUnit (i j : ι) : IsUnit (c.u i j) :=
  isUnit_iff_exists_inv.mpr ⟨_, c.mul_symm i j⟩

/-- The cocycle with identity transitions. -/
def trivial (U : ι → X.Opens) : UnitCocycle U :=
  ⟨fun _ _ => 1, fun _ => rfl, fun _ _ _ => by rw [map_one, map_one, map_one, one_mul]⟩

/-- Multiply two cocycles componentwise. -/
def mul (c' : UnitCocycle U) : UnitCocycle U :=
  ⟨fun i j => c.u i j * c'.u i j,
    fun i => by rw [c.refl, one_mul, c'.refl],
    fun i j k => by
      rw [map_mul, map_mul, map_mul, mul_mul_mul_comm, c.cocycle i j k, c'.cocycle i j k]⟩

private lemma cancelMiddle {R : Type u} [CommRing R] (a x y b d z : R) (h : y * b = 1) :
    a * x * y * (b * d * z) = a * (x * d) * z := by
  simp only [mul_assoc]
  rw [← mul_assoc y b, h, one_mul]

/-- Change the transition functions by a choice of local units. -/
def twist (h : ∀ i, Γ(X, U i)ˣ) : UnitCocycle U where
  u i j := (rO inf_le_left (h i).val * c.u i j) * rO inf_le_right ((h j)⁻¹).val
  refl i := by
    rw [c.refl, mul_one]
    exact (map_mul (rO (inf_le_left : U i ⊓ U i ≤ U i)) _ _).symm.trans
      ((congrArg (rO inf_le_left) (Units.mul_inv (h i))).trans (map_one _))
  cocycle i j k := by
    simp only [map_mul, rO_rO]
    rw [cancelMiddle, c.cocycle]
    let b : U i ⊓ U j ⊓ U k ≤ U j := inf_le_left.trans inf_le_right
    exact (map_mul (rO b) _ _).symm.trans
      ((congrArg (rO b) (Units.inv_mul (h j))).trans (map_one _))

/-- Pull back the transition functions along a scheme morphism. -/
def comap {X' : Scheme.{u}} (g : X' ⟶ X) : UnitCocycle (fun i => g ⁻¹ᵁ U i) where
  u i j := (g.app (U i ⊓ U j)).hom (c.u i j)
  refl i := (congrArg (g.app _).hom (c.refl i)).trans (map_one _)
  cocycle i j k := by
    have res {A B : X.Opens} (a : B ≤ A) (v : Γ(X, A)) :
        (g.app B).hom (rO a v) = rO (g.preimage_mono a) ((g.app A).hom v) :=
      ConcreteCategory.congr_hom (g.naturality (homOfLE a).op) v
    have h := congrArg (g.app (U i ⊓ U j ⊓ U k)).hom (c.cocycle i j k)
    simp only [map_mul, res] at h
    exact h

end UnitCocycle

namespace GlueOfCocycle

variable (c : UnitCocycle U)

/-- Coordinate comparison on a smaller open of the double overlap. -/
def compareAt (i j : ι) {V : X.Opens} (a : V ≤ U i) (b : V ≤ U j) :
    Γ(X, V) ≃ₗ[Γ(X, V)] Γ(X, V) where
  toFun x := rO (le_inf b a) (c.u j i) * x
  invFun x := rO (le_inf a b) (c.u i j) * x
  left_inv x := by
    dsimp only
    erw [← mul_assoc, c.cocycle_le i j i (le_inf a b) (le_inf b a) (le_inf a a),
      c.refl, map_one, one_mul]
  right_inv x := by
    dsimp only
    erw [← mul_assoc, c.cocycle_le j i j (le_inf b a) (le_inf a b) (le_inf b b),
      c.refl, map_one, one_mul]
  map_add' _ _ := mul_add _ _ _
  map_smul' r x := mul_left_comm _ r x

/-- Gluing data for the local copies of the structure sheaf. -/
def datum : TopCat.Sheaf.OModuleGlueData X.ringCatSheaf.obj U where
  sheaf i := (𝟙_ X.Modules).val.toOModuleLocalPresheaf (U i)
  isSheaf i := PresheafOfModules.isSheaf_toOModuleLocalPresheaf (𝟙_ X.Modules).isSheaf (U i)
  trans := fun i j {_} a b => compareAt c i j a b
  trans_map := fun i j {V _} a b h (x : Γ(X, V)) => by
    change rO (le_inf (h.trans b) (h.trans a)) (c.u j i) * rO h x =
      rO h (rO (le_inf b a) (c.u j i) * x)
    rw [map_mul, rO_rO]
  trans_trans := fun i j k {V} a b d (x : Γ(X, V)) => by
    change rO (le_inf d b) (c.u k j) * (rO (le_inf b a) (c.u j i) * x) =
      rO (le_inf d a) (c.u k i) * x
    erw [← mul_assoc, c.cocycle_le k j i (le_inf d b) (le_inf b a) (le_inf d a)]

variable (T : X.Opens)

theorem leTi (i j : ι) : T ⊓ (U i ⊓ U j) ≤ T ⊓ U i :=
  le_inf inf_le_left (inf_le_right.trans inf_le_left)

theorem leTj (i j : ι) : T ⊓ (U i ⊓ U j) ≤ T ⊓ U j :=
  le_inf inf_le_left (inf_le_right.trans inf_le_right)

theorem leij (i j : ι) : T ⊓ (U i ⊓ U j) ≤ U i ⊓ U j := inf_le_right

/-- Families of functions satisfying the transition equations. -/
abbrev families : AddSubgroup (∀ i, Γ(X, T ⊓ U i)) :=
  (datum c).toAddGlueData.sectionsAddSubgroup T

variable {c T}

/-- Convert between the chart-overlap convention and the Stacks product of restrictions. -/
theorem mem_families {x : ∀ i, Γ(X, T ⊓ U i)} :
    x ∈ families c T ↔ ∀ i j, rO (leTi T i j) (x i) =
      rO (leij T i j) (c.u i j) * rO (leTj T i j) (x j) := by
  constructor
  · intro hx i j
    let y : (datum c).toAddGlueData.toGlueData.Sections T := ⟨x, hx⟩
    exact (y.trans_map_eq j i (leTj T i j) (leTi T i j)).symm
  · intro hx i j
    let h : T ⊓ U i ⊓ (T ⊓ U j) ≤ T ⊓ (U j ⊓ U i) :=
      le_inf (inf_le_left.trans inf_le_left)
        (le_inf (inf_le_right.trans inf_le_right) (inf_le_left.trans inf_le_right))
    have eq := congrArg (rO h) (hx j i).symm
    rw [map_mul, rO_rO, rO_rO, rO_rO] at eq
    exact eq

end GlueOfCocycle

/-- The module obtained by gluing along the cocycle. -/
def glueOfCocycle (c : UnitCocycle U) : X.Modules :=
  ⟨(datum c).gluedPresheafOfModules, (datum c).isSheaf_gluedPresheafOfModules⟩

theorem glueOfCocycle_sections_eq (c : UnitCocycle U) (T : X.Opens) :
    (Γ(glueOfCocycle c, T) : Type u) = GlueOfCocycle.families c T := rfl

theorem glue_map_val (c : UnitCocycle U) {T T' : X.Opens} (h : T' ≤ T) (p : Γ(glueOfCocycle c, T))
  (i : ι) :
    (((glueOfCocycle c).presheaf.map (homOfLE h).op p : Γ(glueOfCocycle c, T')) :
      GlueOfCocycle.families c T').val i =
      rO (inf_le_inf_right (U i) h) ((p : GlueOfCocycle.families c T).val i) := rfl

theorem glue_smul_val (c : UnitCocycle U) {T : X.Opens} (g : Γ(X, T)) (p : Γ(glueOfCocycle c, T))
  (i : ι) :
    ((g • p : Γ(glueOfCocycle c, T)) : GlueOfCocycle.families c T).val i =
      rO (inf_le_left : T ⊓ U i ≤ T) g *
        (show Γ(X, T ⊓ U i) from (p : GlueOfCocycle.families c T).val i) := rfl

/-- Projection to the component on a single chart. -/
def glueComponent (c : UnitCocycle U) (T : X.Opens) (i : ι) :
    Γ(glueOfCocycle c, T) →+ Γ(X, T ⊓ U i) :=
  AddMonoidHom.mk' (fun x => (x : families c T).val i) (fun _ _ => rfl)

theorem glue_ext (c : UnitCocycle U) {T : X.Opens} {p q : Γ(glueOfCocycle c, T)}
    (h : ∀ i, glueComponent c T i p = glueComponent c T i q) : p = q :=
  Subtype.ext (funext h)

theorem glueComponent_transition (c : UnitCocycle U) (T : X.Opens) (i j : ι) (p : Γ(glueOfCocycle
  c, T)) :
    rO (GlueOfCocycle.leTi T i j) (glueComponent c T i p) =
      rO (GlueOfCocycle.leij T i j) (c.u i j) * rO (GlueOfCocycle.leTj T i j) (glueComponent c T j
        p) :=
  mem_families.mp (p : families c T).property i j

theorem glueComponent_map (c : UnitCocycle U) {T T' : X.Opens} (h : T' ≤ T) (i : ι) (p :
  Γ(glueOfCocycle c, T)) :
    glueComponent c T' i ((glueOfCocycle c).presheaf.map (homOfLE h).op p) =
      rO (inf_le_inf_right (U i) h) (glueComponent c T i p) :=
  glue_map_val c h p i

theorem glueComponent_smul (c : UnitCocycle U) {T : X.Opens} (g : Γ(X, T)) (i : ι) (p :
  Γ(glueOfCocycle c, T)) :
    glueComponent c T i (g • p) = rO inf_le_left g * glueComponent c T i p :=
  glue_smul_val c g p i

/-- Build a section from compatible local functions. -/
def glueMk (c : UnitCocycle U) (T : X.Opens) (x : ∀ i, Γ(X, T ⊓ U i))
    (hx : ∀ i j, rO (GlueOfCocycle.leTi T i j) (x i) =
      rO (GlueOfCocycle.leij T i j) (c.u i j) * rO (GlueOfCocycle.leTj T i j) (x j)) :
        Γ(glueOfCocycle c, T) :=
  (⟨x, mem_families.mpr hx⟩ : families c T)

@[simp] theorem glueComponent_glueMk (c : UnitCocycle U) (T : X.Opens) (x : ∀ i, Γ(X, T ⊓ U i))
    (hx : ∀ i j, rO (GlueOfCocycle.leTi T i j) (x i) =
      rO (GlueOfCocycle.leij T i j) (c.u i j) * rO (GlueOfCocycle.leTj T i j) (x j)) (i : ι) :
    glueComponent c T i (glueMk c T x hx) = x i := rfl

/-- The local frame supplied by a chart. -/
def glueFrame (c : UnitCocycle U) (i : ι) : Γ(glueOfCocycle c, U i) :=
  ((datum c).sectionsLinearEquiv i le_rfl).symm (1 : Γ(X, U i))

theorem glueComponent_glueFrame (c : UnitCocycle U) (i k : ι) :
    glueComponent c (U i) k (glueFrame c i) = rO (le_of_eq (inf_comm (U i) (U k))) (c.u k i) := by
  change rO (le_of_eq (inf_comm (U i) (U k))) (c.u k i) *
    rO (inf_le_left : U i ⊓ U k ≤ U i) 1 = _
  rw [map_one, mul_one]

theorem glueComponent_glueFrame_self (c : UnitCocycle U) (i : ι) :
    glueComponent c (U i) i (glueFrame c i) = 1 :=
  (glueComponent_glueFrame c i i).trans
    ((congrArg (rO (inf_comm (U i) (U i)).le) (c.refl i)).trans (map_one _))

theorem isFrameOn_glueFrame (c : UnitCocycle U) (i : ι) : IsFrameOn (glueFrame c i) (U i) := by
  intro V a _
  let e := (datum c).sectionsLinearEquiv i a
  have eq : (fun g : Γ(X, V) => g •
      (glueOfCocycle c).presheaf.map (homOfLE a).op (glueFrame c i)) = e.symm := by
    funext g
    apply e.injective
    erw [e.apply_symm_apply]
    change rO (le_inf le_rfl a) (glueComponent c V i (g •
      (glueOfCocycle c).presheaf.map (homOfLE a).op (glueFrame c i))) = g
    rw [glueComponent_smul, glueComponent_map, glueComponent_glueFrame_self,
      map_one, mul_one, rO_rO]
    exact rO_refl g
  rw [eq]
  exact e.symm.bijective

theorem map_glueFrame_eq_smul (c : UnitCocycle U) (i j : ι) :
    (glueOfCocycle c).presheaf.map (homOfLE (inf_le_right : U i ⊓ U j ≤ U j)).op (glueFrame c j) =
      c.u i j • (glueOfCocycle c).presheaf.map (homOfLE (inf_le_left : U i ⊓ U j ≤ U i)).op
        (glueFrame c i) := by
  let W := U i ⊓ U j
  apply ((datum c).sectionsLinearEquiv i (inf_le_left : W ≤ U i)).injective
  let h : W ≤ W ⊓ U i := le_inf le_rfl inf_le_left
  change rO h (glueComponent c W i ((glueOfCocycle c).presheaf.map
    (homOfLE inf_le_right).op (glueFrame c j))) =
    rO h (glueComponent c W i (c.u i j • (glueOfCocycle c).presheaf.map
      (homOfLE inf_le_left).op (glueFrame c i)))
  rw [glueComponent_map, glueComponent_glueFrame, glueComponent_smul, glueComponent_map,
    glueComponent_glueFrame_self, map_one, mul_one, rO_rO, rO_rO, rO_rO]

end AlgebraicGeometry.Scheme.Modules

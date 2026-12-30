/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.Group.Hom.Defs
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.Logic.Equiv.Basic
public import Nyll.SchemeTheory.GroupSchemes.RelativeGroupLaw.BaseChange
public import Nyll.SchemeTheory.BaseChange.SchemeHomOver
public import Nyll.SchemeTheory.CategoryTheory.SchemeHomOver

public import Mathlib.Algebra.Group.Subgroup.Defs

/-! # Simultaneous kernels

The slice adjunction converts a unit equation into a point of its fibre.
The inclusion of each fibre is monic, so the two lifts to the intersection
are unique. Transfer the subgroup of solutions back to the intersection.
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra

namespace GoodReductionJacobian
namespace RelativeGroupLaw

section IsHom

variable {R : Type u} [CommRing R] {A A' A'' : Scheme.{u}}
  {f : A ⟶ Spec (CommRingCat.of R)} {f' : A' ⟶ Spec (CommRingCat.of R)} {f'' : A'' ⟶ Spec
    (CommRingCat.of R)}

/-- Postcomposition is multiplicative on each test object. -/
def IsHom (G : RelativeGroupLaw R f) (G' : RelativeGroupLaw R f') (ψ : SchemeHomOver f f') : Prop :=
  ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) (x y : SchemeHomOver t f),
    NeronModelInfra.schemeHomOverComp (G.mul t x y) ψ =
      G'.mul t (NeronModelInfra.schemeHomOverComp x ψ) (NeronModelInfra.schemeHomOverComp y ψ)

namespace IsHom

variable {G : RelativeGroupLaw R f} {G' : RelativeGroupLaw R f'} {G'' : RelativeGroupLaw R f''}

theorem mul {ψ : SchemeHomOver f f'} (h : IsHom G G' ψ) {T : Scheme.{u}}
    (t : T ⟶ Spec (CommRingCat.of R)) (x y : SchemeHomOver t f) :
    NeronModelInfra.schemeHomOverComp (G.mul t x y) ψ =
      G'.mul t (NeronModelInfra.schemeHomOverComp x ψ) (NeronModelInfra.schemeHomOverComp y ψ) :=
  h t x y

/-- Bundle the action on each test object. -/
def pointMap {ψ : SchemeHomOver f f'} (h : IsHom G G' ψ) {T : Scheme.{u}}
    (t : T ⟶ Spec (CommRingCat.of R)) :
    let : Group (SchemeHomOver t f) := G.pointGroup t
    let : Group (SchemeHomOver t f') := G'.pointGroup t
    SchemeHomOver t f →* SchemeHomOver t f' := by
  let _ := G.pointGroup t
  let _ := G'.pointGroup t
  exact MonoidHom.mk' (mapPt ψ.val ψ.property) (h t)

theorem one {ψ : SchemeHomOver f f'} (h : IsHom G G' ψ) {T : Scheme.{u}}
    (t : T ⟶ Spec (CommRingCat.of R)) :
    NeronModelInfra.schemeHomOverComp (G.one t) ψ = G'.one t := by
  let : Group (SchemeHomOver t f) := G.pointGroup t
  let : Group (SchemeHomOver t f') := G'.pointGroup t
  exact (h.pointMap t).map_one

theorem inv {ψ : SchemeHomOver f f'} (h : IsHom G G' ψ) {T : Scheme.{u}}
    (t : T ⟶ Spec (CommRingCat.of R)) (x : SchemeHomOver t f) :
    NeronModelInfra.schemeHomOverComp (G.inv t x) ψ = G'.inv t (NeronModelInfra.schemeHomOverComp x
      ψ) := by
  let : Group (SchemeHomOver t f) := G.pointGroup t
  let : Group (SchemeHomOver t f') := G'.pointGroup t
  exact map_inv (h.pointMap t) x

/-- Postcomposition commutes with repeated multiplication of a point. -/
theorem nsmul {ψ : SchemeHomOver f f'} (h : IsHom G G' ψ) {T : Scheme.{u}}
    (t : T ⟶ Spec (CommRingCat.of R)) (n : ℕ) (x : SchemeHomOver t f) :
    NeronModelInfra.schemeHomOverComp (G.nsmul t n x) ψ =
      G'.nsmul t n (NeronModelInfra.schemeHomOverComp x ψ) := by
  let : Group (SchemeHomOver t f) := G.pointGroup t
  let : Group (SchemeHomOver t f') := G'.pointGroup t
  exact map_pow (h.pointMap t) x n

/-- On any test object, the two composites agree after evaluating at a point. -/
theorem nsmul_square {ψ : SchemeHomOver f f'} (h : IsHom G G' ψ) {T : Scheme.{u}}
    {t : T ⟶ Spec (CommRingCat.of R)} (x : SchemeHomOver t f) (n : ℕ) :
    x.val ≫ G.schemeNsmul n ≫ ψ.val = x.val ≫ ψ.val ≫ G'.schemeNsmul n := by
  have p := congrArg Subtype.val (h.nsmul t n x)
  simpa only [NeronModelInfra.schemeHomOverComp_coe, nsmul_point_coe, Category.assoc] using p

theorem schemeNsmul_comp {ψ : SchemeHomOver f f'} (h : IsHom G G' ψ) (n : ℕ) :
    G.schemeNsmul n ≫ ψ.val = ψ.val ≫ G'.schemeNsmul n := by
  simpa only [schemeHomOverId_coe, Category.id_comp] using
    h.nsmul_square (schemeHomOverId f) n

theorem id (G : RelativeGroupLaw R f) : IsHom G G (NeronModelInfra.schemeHomOverId f) := by
  intro T t x y
  exact (schemeHomOverComp_id_right _).trans
    (congrArg₂ (G.mul t) (schemeHomOverComp_id_right x).symm (schemeHomOverComp_id_right y).symm)

theorem comp {ψ : SchemeHomOver f f'} {χ : SchemeHomOver f' f''} (hψ : IsHom G G' ψ) (hχ : IsHom G'
  G'' χ) :
    IsHom G G'' (NeronModelInfra.schemeHomOverComp ψ χ) := by
  intro T t x y
  let _ := G.pointGroup t
  let _ := G'.pointGroup t
  let _ := G''.pointGroup t
  have eq := map_mul ((hχ.pointMap t).comp (hψ.pointMap t)) x y
  change NeronModelInfra.schemeHomOverComp (NeronModelInfra.schemeHomOverComp
    (G.mul t x y) ψ) χ = G''.mul t
      (NeronModelInfra.schemeHomOverComp (NeronModelInfra.schemeHomOverComp x ψ) χ)
      (NeronModelInfra.schemeHomOverComp (NeronModelInfra.schemeHomOverComp y ψ) χ) at eq
  simpa only [NeronModelInfra.schemeHomOverComp_assoc] using eq

end IsHom

/-- Preservation of the zeroth power supplies preservation of the unit. -/
theorem schemeNsmul_comp_eq_comp_schemeNsmul_of_hom
    {R : Type u} [CommRing R]
    {B : Scheme.{u}} {g : B ⟶ Spec (CommRingCat.of R)} (LB : RelativeGroupLaw R g)
    {J : Scheme.{u}} {f : J ⟶ Spec (CommRingCat.of R)} (L : RelativeGroupLaw R f)
    (u : SchemeHomOver g f)
    (hu : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) (x y : SchemeHomOver t g),
      NeronModelInfra.schemeHomOverComp (LB.mul t x y) u =
        L.mul t (NeronModelInfra.schemeHomOverComp x u) (NeronModelInfra.schemeHomOverComp y u)) :
    (∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)),
        NeronModelInfra.schemeHomOverComp (LB.one t) u = L.one t) ∧
    (∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) (n : ℕ) (x : SchemeHomOver t g),
        NeronModelInfra.schemeHomOverComp (LB.nsmul t n x) u =
          L.nsmul t n (NeronModelInfra.schemeHomOverComp x u)) ∧
    (∀ n : ℕ, LB.schemeNsmul n ≫ u.val = u.val ≫ L.schemeNsmul n) :=
  by
    have h : LB.IsHom L u := hu
    refine ⟨?_, fun t n x => h.nsmul t n x, h.schemeNsmul_comp⟩
    intro T t
    exact h.nsmul t 0 (LB.one t)

theorem IsHom.fibreRestrictAlong {R' : Type u} [CommRing R'] (ι : Spec (CommRingCat.of R') ⟶ Spec
  (CommRingCat.of R))
    {B : Scheme.{u}} {g : B ⟶ Spec (CommRingCat.of R)} {Gg : RelativeGroupLaw R g} {Gf :
      RelativeGroupLaw R f}
    {ψ : SchemeHomOver g f} (h : IsHom Gg Gf ψ) :
    IsHom (Gg.baseChange ι) (Gf.baseChange ι) (NeronModelInfra.fibreRestrictAlong ι f g ψ) := by
  intro T t x y
  apply (baseChangePointEquiv ι (f := f) t).injective
  change baseChangePointToBase ι (NeronModelInfra.schemeHomOverComp _ _) =
    baseChangePointToBase ι ((Gf.baseChange ι).mul _ _ _)
  simp only [baseChangePointToBase_comp_fibreRestrictAlong, baseChangePointToBase_mul]
  exact h _ _ _

end IsHom

section UnitKernel

variable {R : Type u} [CommRing R] {A A' : Scheme.{u}}
  {f : A ⟶ Spec (CommRingCat.of R)} {f' : A' ⟶ Spec (CommRingCat.of R)}

/-- The identity point over a test scheme is obtained from the identity section. -/
theorem one_coe_eq (G' : RelativeGroupLaw R f') {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) :
    (G'.one t).val = t ≫ (G'.one (𝟙 (Spec (CommRingCat.of R)))).val :=
  (congrArg Subtype.val (G'.one_natural (𝟙 _) t t (Category.comp_id t))).symm

variable (L : RelativeGroupLaw R f') (q : SchemeHomOver f f')

local notation "unit" => Subtype.val (RelativeGroupLaw.one L (𝟙 (Spec (CommRingCat.of R))))
local notation "ιₖ" => pullback.fst (Subtype.val q) unit
local notation "strₖ" => pullback.snd (Subtype.val q) unit

theorem unitKernel_fst_comp_base : ιₖ ≫ f = strₖ := by
  have e := congrArg (· ≫ f') (pullback.condition (f := q.val) (g := unit))
  simpa only [Category.assoc, q.property, (L.one (𝟙 _)).property, Category.comp_id] using e

/-- A triangle over the unit is a point of the original scheme solving the unit equation. -/
def unitEquationTriangle {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) :
    SchemeHomOver (t ≫ unit) q.val ≃
      {x : SchemeHomOver t f // NeronModelInfra.schemeHomOverComp x q = L.one t} where
  toFun x := ⟨⟨x.val, by
    have e := congrArg (· ≫ f') x.property
    simpa only [Category.assoc, q.property, (L.one (𝟙 _)).property, Category.comp_id] using e⟩,
    Subtype.ext (x.property.trans (L.one_coe_eq t).symm)⟩
  invFun x := ⟨x.val.val, (congrArg Subtype.val x.property).trans (L.one_coe_eq t)⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Transpose along the unit and interpret the resulting triangle. -/
noncomputable def unitKernelPointEquiv {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) :
    SchemeHomOver t strₖ ≃
      {x : SchemeHomOver t f // NeronModelInfra.schemeHomOverComp x q = L.one t} :=
  (pullbackPoints unit q.val t).trans (L.unitEquationTriangle q t)

theorem unitKernelPointEquiv_symm_comp_fst {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R))
    (x : {x : SchemeHomOver t f // NeronModelInfra.schemeHomOverComp x q = L.one t}) :
    ((L.unitKernelPointEquiv q t).symm x).val ≫ ιₖ = x.val.val :=
  congrArg Subtype.val (congrArg Subtype.val ((L.unitKernelPointEquiv q t).apply_symm_apply x))

theorem comp_eq_one_of_unitKernel_lift {T : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of R)}
    (x : SchemeHomOver t f) (y : T ⟶ pullback q.val unit) (hy : y ≫ ιₖ = x.val) :
    NeronModelInfra.schemeHomOverComp x q = L.one t := by
  apply Subtype.ext
  have e : y ≫ strₖ = t := by
    rw [← L.unitKernel_fst_comp_base q, ← Category.assoc, hy, x.property]
  rw [NeronModelInfra.schemeHomOverComp_coe, ← hy, Category.assoc, pullback.condition,
    ← Category.assoc, e, L.one_coe_eq t]

end UnitKernel

section MultiplicationKernel



variable {K : Type u} [CommRing K] {A : Scheme.{u}}
  {f : A ⟶ Spec (CommRingCat.of K)} (G : RelativeGroupLaw K f)

/-- Torsion points over any test scheme are points of the multiplication kernel. -/
noncomputable def torsionSubsetEquivSchemeKerPoints {T : Scheme.{u}}
    (t : T ⟶ Spec (CommRingCat.of K)) (n : ℕ) :
    G.torsionSubset t n ≃ SchemeHomOver t (G.schemeKerStr n) := by
  let q := G.nsmul f n idPoint
  let compare : G.torsionSubset t n ≃
      {x : SchemeHomOver t f // NeronModelInfra.schemeHomOverComp x q = G.one t} :=
    Equiv.subtypeEquivRight fun x => by
      change G.nsmul t n x = G.one t ↔ NeronModelInfra.schemeHomOverComp x q = G.one t
      have h : NeronModelInfra.schemeHomOverComp x q = G.nsmul t n x :=
        Subtype.ext (G.nsmul_point_coe n x).symm
      rw [h]
  exact compare.trans (G.unitKernelPointEquiv q t).symm

/-- The kernel comparison retains the underlying point over any test scheme. -/
theorem torsionSubsetEquivSchemeKerPoints_comp_fst {T : Scheme.{u}}
    (t : T ⟶ Spec (CommRingCat.of K)) (n : ℕ) (x : G.torsionSubset t n) :
    (G.torsionSubsetEquivSchemeKerPoints t n x).val ≫
        pullback.fst (G.schemeNsmul n) (G.one (𝟙 (Spec (CommRingCat.of K)))).val = x.val.val :=
  pullback.lift_fst _ _ _

end MultiplicationKernel

/-- The single unit equation is represented by a closed subscheme. -/
theorem unitEquationClosed {k : Type u} [Field k] {D Y : Scheme.{u}}
    {d : D ⟶ Spec (CommRingCat.of k)} {g : Y ⟶ Spec (CommRingCat.of k)}
    (L : RelativeGroupLaw k g) (ν : SchemeHomOver d g) :
    ∃ (K : Scheme.{u}) (j : K ⟶ D), IsClosedImmersion j ∧
      ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) (a : SchemeHomOver t d),
        NeronModelInfra.schemeHomOverComp a ν = L.one t ↔ ∃ b : T ⟶ K, b ≫ j = a.val := by
  let e := L.one (𝟙 (Spec (CommRingCat.of k)))
  have : IsClosedImmersion e.val := isClosedImmersion_of_comp_eq_id g _ e.property
  refine ⟨_, pullback.fst ν.val e.val, inferInstance, ?_⟩
  intro T t a
  exact ⟨fun h => ⟨_, L.unitKernelPointEquiv_symm_comp_fst ν t ⟨a, h⟩⟩,
    fun ⟨b, hb⟩ => L.comp_eq_one_of_unitKernel_lift ν a b hb⟩

/-- Impose the first unit equation, then impose the second on that closed subscheme. -/
theorem exists_isClosedImmersion_comp_eq_one_iff
    {k : Type u} [Field k] {D D₁ D₂ : Scheme.{u}}
    {d : D ⟶ Spec (CommRingCat.of k)} {d₁ : D₁ ⟶ Spec (CommRingCat.of k)} {d₂ : D₂ ⟶ Spec
      (CommRingCat.of k)}
    (L₁ : RelativeGroupLaw k d₁) (L₂ : RelativeGroupLaw k d₂)
    (ν₁ : SchemeHomOver d d₁) (ν₂ : SchemeHomOver d d₂) :
    ∃ (K : Scheme.{u}) (j : K ⟶ D), IsClosedImmersion j ∧
      ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) (a : SchemeHomOver t d),
        (NeronModelInfra.schemeHomOverComp a ν₁ = L₁.one t ∧ NeronModelInfra.schemeHomOverComp a ν₂
          = L₂.one t) ↔
          ∃ b : T ⟶ K, b ≫ j = a.val := by
  obtain ⟨U, i, hi, first⟩ := L₁.unitEquationClosed ν₁
  let q : SchemeHomOver (i ≫ d) d₂ := ⟨i ≫ ν₂.val, by rw [Category.assoc, ν₂.property]⟩
  obtain ⟨V, j, hj, second⟩ := L₂.unitEquationClosed q
  refine ⟨V, j ≫ i, inferInstance, ?_⟩
  intro T t x
  have restriction (y : T ⟶ U) (e : y ≫ i = x.val) :
      NeronModelInfra.schemeHomOverComp
        (⟨y, by rw [← Category.assoc, e, x.property]⟩ : SchemeHomOver t (i ≫ d)) q =
      NeronModelInfra.schemeHomOverComp x ν₂ := by
    exact Subtype.ext ((Category.assoc y i ν₂.val).symm.trans (congrArg (· ≫ ν₂.val) e))
  rw [first]
  constructor
  · rintro ⟨⟨y, e⟩, hx⟩
    obtain ⟨z, hz⟩ := (second t _).mp ((restriction y e).trans hx)
    exact ⟨z, (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ i) hz).trans e)⟩
  · rintro ⟨z, hz⟩
    have e := (Category.assoc z j i).trans hz
    refine ⟨⟨z ≫ j, e⟩, (restriction _ e).symm.trans ?_⟩
    exact (second t _).mpr ⟨z, rfl⟩

section KerPair

variable {R : Type u} [CommRing R] {A A' : Scheme.{u}}
  {f : A ⟶ Spec (CommRingCat.of R)} {f' : A' ⟶ Spec (CommRingCat.of R)}

/-- First projection of the unit inverse image. -/
abbrev unitLeg (G' : RelativeGroupLaw R f') (q : SchemeHomOver f f') :=
  pullback.fst q.val (G'.one (𝟙 _)).val

/-- The scheme representing the two simultaneous kernel equations. -/
abbrev kerPair (G' : RelativeGroupLaw R f') (φ : Fin 2 → SchemeHomOver f f') : Scheme.{u} :=
  pullback (G'.unitLeg (φ 0)) (G'.unitLeg (φ 1))

/-- Projection from the common kernel to the original scheme. -/
abbrev kerPairι (G' : RelativeGroupLaw R f') (φ : Fin 2 → SchemeHomOver f f') : kerPair G' φ ⟶ A :=
  pullback.fst (G'.unitLeg (φ 0)) (G'.unitLeg (φ 1)) ≫ G'.unitLeg (φ 0)

/-- Structure morphism of the common kernel. -/
abbrev kerPairStr (G' : RelativeGroupLaw R f') (φ : Fin 2 → SchemeHomOver f f') :
    kerPair G' φ ⟶ Spec (CommRingCat.of R) :=
  kerPairι G' φ ≫ f

variable (G' : RelativeGroupLaw R f') (φ : Fin 2 → SchemeHomOver f f')

theorem kerLeg_snd_eq (i : Fin 2) :
    pullback.snd (φ i).val (G'.one (𝟙 (Spec (CommRingCat.of R)))).val =
      pullback.fst (φ i).val (G'.one (𝟙 (Spec (CommRingCat.of R)))).val ≫ f :=
  (G'.unitKernel_fst_comp_base (φ i)).symm

@[reassoc]
theorem kerPair_snd_fst :
    pullback.snd (pullback.fst (φ 0).val (G'.one (𝟙 (Spec (CommRingCat.of R)))).val)
        (pullback.fst (φ 1).val (G'.one (𝟙 (Spec (CommRingCat.of R)))).val) ≫
      pullback.fst (φ 1).val (G'.one (𝟙 (Spec (CommRingCat.of R)))).val = kerPairι G' φ :=
  pullback.condition.symm

theorem kerPairι_mono : Mono (kerPairι G' φ) := by
  have : Mono (G'.one (𝟙 (Spec (CommRingCat.of R)))).val :=
    mono_of_mono_fac (G'.one (𝟙 _)).property
  infer_instance

theorem kerPair_factors (i : Fin 2) :
    ∃ j : kerPair G' φ ⟶ pullback (φ i).val (G'.one (𝟙 _)).val,
      j ≫ G'.unitLeg (φ i) = kerPairι G' φ := by
  fin_cases i
  · exact ⟨pullback.fst _ _, rfl⟩
  · exact ⟨pullback.snd _ _, kerPair_snd_fst G' φ⟩

theorem kerPairι_comp (i : Fin 2) :
    kerPairι G' φ ≫ (φ i).val = kerPairStr G' φ ≫ (G'.one (𝟙 (Spec (CommRingCat.of R)))).val := by
  obtain ⟨j, e⟩ := kerPair_factors G' φ i
  have eq := G'.comp_eq_one_of_unitKernel_lift (φ i)
    (⟨kerPairι G' φ, rfl⟩ : SchemeHomOver (kerPairStr G' φ) f) j e
  exact (congrArg Subtype.val eq).trans (G'.one_coe_eq _)

theorem kerPairι_mem {T : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of R)} (z : SchemeHomOver t
  (kerPairStr G' φ))
    (i : Fin 2) :
    NeronModelInfra.schemeHomOverComp (⟨z.val ≫ kerPairι G' φ,
      by rw [Category.assoc]; exact z.property⟩ : SchemeHomOver t f)
      (φ i) = G'.one t := by
  obtain ⟨j, e⟩ := kerPair_factors G' φ i
  exact G'.comp_eq_one_of_unitKernel_lift (φ i) _ (z.val ≫ j)
    ((Category.assoc _ _ _).trans (congrArg (z.val ≫ ·) e))

/-- Combine the two canonical lifts to the individual unit fibres. -/
def kerPairLift {T : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of R)} (x : SchemeHomOver t f)
    (hx : ∀ i, NeronModelInfra.schemeHomOverComp x (φ i) = G'.one t) : T ⟶ kerPair G' φ :=
  let y (i : Fin 2) := (G'.unitKernelPointEquiv (φ i) t).symm ⟨x, hx i⟩
  pullback.lift (y 0).val (y 1).val
    ((G'.unitKernelPointEquiv_symm_comp_fst (φ 0) t ⟨x, hx 0⟩).trans
      (G'.unitKernelPointEquiv_symm_comp_fst (φ 1) t ⟨x, hx 1⟩).symm)

@[simp]
theorem kerPairLift_ι {T : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of R)} (x : SchemeHomOver t f)
    (hx : ∀ i, NeronModelInfra.schemeHomOverComp x (φ i) = G'.one t) :
    kerPairLift G' φ x hx ≫ kerPairι G' φ = x.val := by
  simp only [kerPairLift, kerPairι, unitLeg, pullback.lift_fst_assoc]
  exact G'.unitKernelPointEquiv_symm_comp_fst (φ 0) t ⟨x, hx 0⟩

/-- Projection of the kernel pair as a morphism over the base. -/
abbrev kerPairιOver : SchemeHomOver (kerPairStr G' φ) f :=
  ⟨kerPairι G' φ, rfl⟩

/-- The simultaneous solution set is represented by the kernel intersection. -/
def kerPairPointEquiv {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) :
    SchemeHomOver t (kerPairStr G' φ) ≃
      {x : SchemeHomOver t f // ∀ i, NeronModelInfra.schemeHomOverComp x (φ i) = G'.one t} where
  toFun z := ⟨NeronModelInfra.schemeHomOverComp z (kerPairιOver G' φ), kerPairι_mem G' φ z⟩
  invFun x := ⟨kerPairLift G' φ x.val x.property, (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ f) (kerPairLift_ι G' φ x.val x.property)).trans x.val.property)⟩
  left_inv z := by
    have : Mono (kerPairι G' φ) := kerPairι_mono G' φ
    exact Subtype.ext ((cancel_mono (kerPairι G' φ)).mp
      (kerPairLift_ι G' φ (NeronModelInfra.schemeHomOverComp z (kerPairιOver G' φ))
        (kerPairι_mem G' φ z)))
  right_inv x := Subtype.ext (Subtype.ext (kerPairLift_ι G' φ x.val x.property))

@[simp]
theorem kerPairPointEquiv_apply_coe_coe {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R))
    (z : SchemeHomOver t (kerPairStr G' φ)) :
    ((kerPairPointEquiv G' φ t z).val).val = z.val ≫ kerPairι G' φ :=
  rfl
@[simp]
theorem kerPairPointEquiv_symm_apply_coe {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R))
    (x : {x : SchemeHomOver t f // ∀ i, NeronModelInfra.schemeHomOverComp x (φ i) = G'.one t}) :
    ((kerPairPointEquiv G' φ t).symm x).val ≫ kerPairι G' φ = x.val.val :=
  kerPairLift_ι G' φ x.val x.property

theorem kerPairPointEquiv_natural {T T' : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R))
    (t' : T' ⟶ Spec (CommRingCat.of R)) (ψ : T' ⟶ T) (hψ : ψ ≫ t = t') (z : SchemeHomOver t
      (kerPairStr G' φ)) :
    (kerPairPointEquiv G' φ t' (schemeHomOverComp ψ hψ z)).val =
      schemeHomOverComp ψ hψ (kerPairPointEquiv G' φ t z).val :=
  NeronModelInfra.schemeHomOverComp_assoc ⟨ψ, hψ⟩ z (kerPairιOver G' φ)

theorem kerPairPoint_ext {T : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of R)} {z w : SchemeHomOver t
  (kerPairStr G' φ)}
    (h : z.val ≫ kerPairι G' φ = w.val ≫ kerPairι G' φ) : z = w :=
  by
    have : Mono (kerPairι G' φ) := kerPairι_mono G' φ
    exact Subtype.ext ((cancel_mono (kerPairι G' φ)).mp h)

end KerPair

section KerPairLaw

variable {R : Type u} [CommRing R] {A A' : Scheme.{u}}
  {f : A ⟶ Spec (CommRingCat.of R)} {f' : A' ⟶ Spec (CommRingCat.of R)}
variable (G : RelativeGroupLaw R f) (G' : RelativeGroupLaw R f') (φ : Fin 2 → SchemeHomOver f f')
  (hφ : ∀ i, IsHom G G' (φ i))

section

variable {G G' φ}
include hφ

theorem kerPair_mul_mem {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) {x y : SchemeHomOver t f}
    (hx : ∀ i, NeronModelInfra.schemeHomOverComp x (φ i) = G'.one t)
    (hy : ∀ i, NeronModelInfra.schemeHomOverComp y (φ i) = G'.one t) (i : Fin 2) :
    NeronModelInfra.schemeHomOverComp (G.mul t x y) (φ i) = G'.one t := by
  rw [hφ i t, hx i, hy i, G'.one_mul]

theorem kerPair_one_mem {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) (i : Fin 2) :
    NeronModelInfra.schemeHomOverComp (G.one t) (φ i) = G'.one t :=
  IsHom.one (hφ i) t

theorem kerPair_inv_mem {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) {x : SchemeHomOver t f}
    (hx : ∀ i, NeronModelInfra.schemeHomOverComp x (φ i) = G'.one t) (i : Fin 2) :
    NeronModelInfra.schemeHomOverComp (G.inv t x) (φ i) = G'.one t := by
  let _ := G'.pointGroup t
  rw [IsHom.inv (hφ i) t, hx i]
  exact inv_one

end

/-- Pull the subgroup of simultaneous solutions back to the representing object. -/
@[instance_reducible] def kerPairGroup {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) :
    Group (SchemeHomOver t (kerPairStr G' φ)) :=
  let _ := G.pointGroup t
  let H : Subgroup (SchemeHomOver t f) :=
    { carrier := {x | ∀ i, NeronModelInfra.schemeHomOverComp x (φ i) = G'.one t}
      mul_mem' := fun hx hy => kerPair_mul_mem hφ t hx hy
      one_mem' := kerPair_one_mem hφ t
      inv_mem' := fun hx => kerPair_inv_mem hφ t hx }
  let e : SchemeHomOver t (kerPairStr G' φ) ≃ H := kerPairPointEquiv G' φ t
  e.group

theorem kerPairGroup_mul {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R))
    (x y : SchemeHomOver t (kerPairStr G' φ)) :
    let _ := kerPairGroup G G' φ hφ t
    (kerPairPointEquiv G' φ t (x * y)).val =
      G.mul t (kerPairPointEquiv G' φ t x).val (kerPairPointEquiv G' φ t y).val :=
  congrArg Subtype.val ((kerPairPointEquiv G' φ t).apply_symm_apply
    ⟨_, kerPair_mul_mem hφ t (kerPairPointEquiv G' φ t x).property
      (kerPairPointEquiv G' φ t y).property⟩)

/-- The intersection inherits the group operation from the ambient group. -/
def kerPairLaw : RelativeGroupLaw R (kerPairStr G' φ) :=
  ofPointGroups (fun _ t => kerPairGroup G G' φ hφ t) fun t t' ψ hψ x y => by
    apply (kerPairPointEquiv G' φ t').injective
    apply Subtype.ext
    rw [kerPairPointEquiv_natural, kerPairGroup_mul G G' φ hφ, G.mul_natural,
      kerPairGroup_mul G G' φ hφ,
      kerPairPointEquiv_natural, kerPairPointEquiv_natural]

@[simp]
theorem kerPairPointEquiv_mul {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R))
    (z w : SchemeHomOver t (kerPairStr G' φ)) :
    (kerPairPointEquiv G' φ t ((kerPairLaw G G' φ hφ).mul t z w)).val =
      G.mul t (kerPairPointEquiv G' φ t z).val (kerPairPointEquiv G' φ t w).val :=
  kerPairGroup_mul G G' φ hφ t z w

@[simp]
theorem kerPairPointEquiv_one {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) :
    (kerPairPointEquiv G' φ t ((kerPairLaw G G' φ hφ).one t)).val = G.one t :=
  congrArg Subtype.val ((kerPairPointEquiv G' φ t).apply_symm_apply
    ⟨_, kerPair_one_mem hφ t⟩)

@[simp]
theorem kerPairPointEquiv_inv {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R))
    (z : SchemeHomOver t (kerPairStr G' φ)) :
    (kerPairPointEquiv G' φ t ((kerPairLaw G G' φ hφ).inv t z)).val =
      G.inv t (kerPairPointEquiv G' φ t z).val :=
  congrArg Subtype.val ((kerPairPointEquiv G' φ t).apply_symm_apply
    ⟨_, kerPair_inv_mem hφ t (kerPairPointEquiv G' φ t z).property⟩)

theorem kerPairι_isHom : IsHom (kerPairLaw G G' φ hφ) G (kerPairιOver G' φ) :=
  fun t x y => kerPairPointEquiv_mul G G' φ hφ t x y

theorem IsCommutative.kerPairLaw (hc : G.IsCommutative) : (kerPairLaw G G' φ hφ).IsCommutative := by
  intro T t x y
  apply kerPairPoint_ext
  exact congrArg Subtype.val ((kerPairGroup_mul G G' φ hφ t x y).trans
    ((hc t _ _).trans (kerPairGroup_mul G G' φ hφ t y x).symm))

theorem kerPairPointEquiv_nsmul {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) (n : ℕ)
    (z : SchemeHomOver t (kerPairStr G' φ)) :
    (kerPairPointEquiv G' φ t ((kerPairLaw G G' φ hφ).nsmul t n z)).val = G.nsmul t n
      (kerPairPointEquiv G' φ t z).val :=
  IsHom.nsmul (kerPairι_isHom G G' φ hφ) t n z

end KerPairLaw

section Properties

variable {R : Type u} [CommRing R] {A A' : Scheme.{u}}
  {f : A ⟶ Spec (CommRingCat.of R)} {f' : A' ⟶ Spec (CommRingCat.of R)}
variable (G' : RelativeGroupLaw R f') (φ : Fin 2 → SchemeHomOver f f')

theorem isClosedImmersion_one [IsSeparated f'] :
    IsClosedImmersion (G'.one (𝟙 (Spec (CommRingCat.of R)))).val := by
  have : IsClosedImmersion ((G'.one (𝟙 (Spec (CommRingCat.of R)))).val ≫ f') := by
    rw [(G'.one (𝟙 _)).property]
    infer_instance
  exact IsClosedImmersion.of_comp _ f'

instance kerPairι_isClosedImmersion [IsSeparated f'] : IsClosedImmersion (kerPairι G' φ) := by
  have := isClosedImmersion_one G'
  infer_instance

instance kerPairStr_locallyOfFiniteType [IsSeparated f'] [LocallyOfFiniteType f] :
    LocallyOfFiniteType (kerPairStr G' φ) := by
  infer_instance

instance kerPairStr_quasiCompact [IsSeparated f'] [QuasiCompact f] : QuasiCompact (kerPairStr G' φ)
  := by
  infer_instance

instance kerPairStr_isSeparated [IsSeparated f'] [IsSeparated f] : IsSeparated (kerPairStr G' φ) :=
  by
  infer_instance

end Properties

end RelativeGroupLaw
end GoodReductionJacobian

end

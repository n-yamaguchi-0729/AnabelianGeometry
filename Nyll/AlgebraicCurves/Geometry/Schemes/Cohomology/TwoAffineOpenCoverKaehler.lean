/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Geometry.Schemes.Cohomology.TwoAffineOpenCoverH1BaseChange
public import Mathlib.RingTheory.Kaehler.Basic
public import Nyll.SchemeTheory.Cohomology.Cech.TwoChartCech

/-! # Čech transport for relative differentials

The lift of an affine square keeps track of coefficients as well as
exact forms. We extend identities on monomials by induction in the
span of the universal derivation, then apply two-chart transport.
-/

@[expose] public noncomputable section

universe u v

namespace KaehlerDifferential

variable {R : Type*} {S : Type*} {A : Type*} {B : Type*} [CommRing R] [CommRing S] [CommRing A]
  [CommRing B]
  [Algebra R A] [Algebra S B]

variable (τ : R →+* S) (φ : A →+* B) (h : φ.comp (algebraMap R A) = (algebraMap S B).comp τ)

/-- Additive map on forms with prescribed values and coefficient action. -/
structure LiftData (φ : A →+* B) (R : Type*) (S : Type*)
    [CommRing R] [CommRing S]
    [Algebra R A] [Algebra S B] where
  /-- Underlying additive map. -/
  additive : Ω[A⁄R] →+ Ω[B⁄S]
  /-- Image of a universal differential. -/
  exact_form : ∀ x, additive (D R A x) = D S B (φ x)
  /-- Compatibility with multiplication by coefficients. -/
  coefficient : ∀ a ω, additive (a • ω) = φ a • additive ω

/-- Construct the additive map on differentials induced by the square. -/
def liftSquare (h : φ.comp (algebraMap R A) = (algebraMap S B).comp τ) :
    LiftData φ R S := by
  let : Algebra A B := φ.toAlgebra
  let : Algebra R S := τ.toAlgebra
  let : Algebra R B := (φ.comp (algebraMap R A)).toAlgebra
  have : IsScalarTower R A B := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower R S B := IsScalarTower.of_algebraMap_eq (RingHom.congr_fun h)
  have : SMulCommClass S A B := ⟨fun s a b => by
    simp only [Algebra.smul_def]
    exact mul_left_comm _ _ _⟩
  let L := KaehlerDifferential.map R S A B
  exact ⟨L.toAddMonoidHom, KaehlerDifferential.map_D R S A B,
    fun a x => (L.map_smul a x).trans (IsScalarTower.algebraMap_smul B a (L x)).symm⟩

/-- Map differentials along a commutative square of rings. -/
def mapOfRingHom (τ : R →+* S) (φ : A →+* B)
    (h : φ.comp (algebraMap R A) = (algebraMap S B).comp τ) : Ω[A⁄R] →ₛₗ[τ] Ω[B⁄S] :=
  let l := liftSquare τ φ h
  { l.additive with
    map_smul' r ω := by
      change l.additive (r • ω) = τ r • l.additive ω
      rw [← IsScalarTower.algebraMap_smul A r, l.coefficient,
        show φ (algebraMap R A r) = algebraMap S B (τ r) from RingHom.congr_fun h r,
        IsScalarTower.algebraMap_smul] }

@[simp] theorem mapOfRingHom_D (a : A) :
    mapOfRingHom τ φ h (D R A a) = D S B (φ a) :=
  (liftSquare τ φ h).exact_form a

theorem mapOfRingHom_smul (a : A) (ω : Ω[A⁄R]) :
    mapOfRingHom τ φ h (a • ω) = φ a • mapOfRingHom τ φ h ω :=
  (liftSquare τ φ h).coefficient a ω

theorem mapOfRingHom_smul_D (a x : A) :
    mapOfRingHom τ φ h (a • D R A x) = φ a • D S B (φ x) :=
  (mapOfRingHom_smul τ φ h a _).trans (congrArg (φ a • ·) (mapOfRingHom_D τ φ h x))

omit [Algebra S B] in
@[elab_as_elim] theorem monomial_induction {P : Ω[A⁄R] → Prop} (ω : Ω[A⁄R])
    (basic : ∀ a b : A, P (a • D R A b)) (zero : P 0)
    (sum : ∀ x y, P x → P y → P (x + y)) : P ω := by
  have mem : ω ∈ Submodule.span A (Set.range (D R A)) :=
    by rw [span_range_derivation]; exact Submodule.mem_top
  have all : ∀ a : A, P (a • ω) := by
    induction mem using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨x, rfl⟩ := hz
      exact fun a => basic a x
    | zero => exact fun a => by simpa only [smul_zero] using zero
    | add x y _ _ hx hy =>
      exact fun a => by rw [smul_add]; exact sum _ _ (hx a) (hy a)
    | smul b x _ hx => exact fun a => by rw [smul_smul]; exact hx (a * b)
  simpa only [one_smul] using all 1

omit [Algebra S B] in
theorem addMonoidHom_ext_smul_D {M : Type*} [AddCommGroup M] {f g : Ω[A⁄R] →+ M}
    (hfg : ∀ a a' : A, f (a • D R A a') = g (a • D R A a')) : f = g := by
  apply AddMonoidHom.ext
  intro ω
  induction ω using monomial_induction with
  | basic a b => exact hfg a b
  | zero => exact (map_zero f).trans (map_zero g).symm
  | sum x y hx hy => rw [map_add, map_add, hx, hy]

theorem mapOfRingHom_congr {τ τ' : R →+* S} {φ φ' : A →+* B} (hφ : φ = φ')
    (h : φ.comp (algebraMap R A) = (algebraMap S B).comp τ) (h' : φ'.comp (algebraMap R A) =
      (algebraMap S B).comp τ')
    (ω : Ω[A⁄R]) : mapOfRingHom τ φ h ω = mapOfRingHom τ' φ' h' ω := by
  induction ω using monomial_induction with
  | basic a x => rw [mapOfRingHom_smul_D, mapOfRingHom_smul_D, hφ]
  | zero => simp only [map_zero]
  | sum x y hx hy => simp only [map_add, hx, hy]

omit [Algebra S B] in
theorem mapOfRingHom_id (h : (RingHom.id A).comp (algebraMap R A) = (algebraMap R A).comp
  (RingHom.id R))
    (ω : Ω[A⁄R]) : mapOfRingHom (RingHom.id R) (RingHom.id A) h ω = ω := by
  induction ω using monomial_induction with
  | basic a x => simp only [mapOfRingHom_smul_D, RingHom.id_apply]
  | zero => simp only [map_zero]
  | sum x y hx hy => simp only [map_add, hx, hy]

theorem mapOfRingHom_comp_apply {T : Type*} {C : Type*} [CommRing T] [CommRing C] [Algebra T C]
    (υ : S →+* T) (ψ : B →+* C) (h₂ : ψ.comp (algebraMap S B) = (algebraMap T C).comp υ)
    (h₃ : (ψ.comp φ).comp (algebraMap R A) = (algebraMap T C).comp (υ.comp τ)) (ω : Ω[A⁄R]) :
    mapOfRingHom υ ψ h₂ (mapOfRingHom τ φ h ω) = mapOfRingHom (υ.comp τ) (ψ.comp φ) h₃ ω := by
  induction ω using monomial_induction with
  | basic a x => simp only [mapOfRingHom_smul_D, RingHom.comp_apply]
  | zero => simp only [map_zero]
  | sum x y hx hy => simp only [map_add, hx, hy]

theorem mapOfRingHom_apply_eq_map [Algebra R S] [Algebra A B] [Algebra R B] [IsScalarTower R A B]
    [IsScalarTower R S B] [SMulCommClass S A B] (hφ : algebraMap A B = φ) (ω : Ω[A⁄R]) :
    mapOfRingHom τ φ h ω = KaehlerDifferential.map R S A B ω := by
  induction ω using monomial_induction with
  | basic a x =>
    rw [mapOfRingHom_smul_D, LinearMap.map_smul, map_D,
      ← IsScalarTower.algebraMap_smul B a, hφ]
  | zero => simp only [map_zero]
  | sum x y hx hy => simp only [map_add, hx, hy]

/-- Restrict a differential to a smaller chart. -/
def restrictForm {U : Type*} {V : Type*} [CommRing U] [CommRing V] [Algebra R U] [Algebra R V]
    (ρ : U →ₐ[R] V) : Ω[U⁄R] →ₗ[R] Ω[V⁄R] :=
  mapOfRingHom (RingHom.id R) ρ.toRingHom (RingHom.ext ρ.commutes)

end KaehlerDifferential

namespace TwoChartCech.Cover

open KaehlerDifferential

variable {R : Type u} [CommRing R] (𝒰 : Cover.{u, v} R)

theorem ρ0_comp_algebraMap_eq_comp_id :
    𝒰.ρ0.toRingHom.comp (algebraMap R 𝒰.A0) = (algebraMap R 𝒰.A01).comp (RingHom.id R) :=
  RingHom.ext 𝒰.ρ0.commutes

theorem ρ1_comp_algebraMap_eq_comp_id :
    𝒰.ρ1.toRingHom.comp (algebraMap R 𝒰.A1) = (algebraMap R 𝒰.A01).comp (RingHom.id R) :=
  RingHom.ext 𝒰.ρ1.commutes

/-- The Cech diagram of differentials. -/
@[reducible] def kaehler : Sections.{u, v, v} 𝒰 where
  M0 := Ω[𝒰.A0⁄R]
  M1 := Ω[𝒰.A1⁄R]
  M01 := Ω[𝒰.A01⁄R]
  r0 := restrictForm 𝒰.ρ0
  r1 := restrictForm 𝒰.ρ1
  r0_smul := mapOfRingHom_smul _ _ 𝒰.ρ0_comp_algebraMap_eq_comp_id
  r1_smul := mapOfRingHom_smul _ _ 𝒰.ρ1_comp_algebraMap_eq_comp_id

theorem kaehler_r0_D (s : 𝒰.A0) : 𝒰.kaehler.r0 (KaehlerDifferential.D R 𝒰.A0 s) =
  KaehlerDifferential.D R 𝒰.A01 (𝒰.ρ0 s) :=
  mapOfRingHom_D _ _ 𝒰.ρ0_comp_algebraMap_eq_comp_id s

theorem kaehler_r0_smul_D (a s : 𝒰.A0) :
    𝒰.kaehler.r0 (a • KaehlerDifferential.D R 𝒰.A0 s) = 𝒰.ρ0 a • KaehlerDifferential.D R 𝒰.A01
      (𝒰.ρ0 s) := by
  rw [Sections.r0_smul, kaehler_r0_D]

theorem kaehler_r1_D (s : 𝒰.A1) : 𝒰.kaehler.r1 (KaehlerDifferential.D R 𝒰.A1 s) =
  KaehlerDifferential.D R 𝒰.A01 (𝒰.ρ1 s) :=
  mapOfRingHom_D _ _ 𝒰.ρ1_comp_algebraMap_eq_comp_id s

theorem kaehler_r1_smul_D (a s : 𝒰.A1) :
    𝒰.kaehler.r1 (a • KaehlerDifferential.D R 𝒰.A1 s) = 𝒰.ρ1 a • KaehlerDifferential.D R 𝒰.A01
      (𝒰.ρ1 s) := by
  rw [Sections.r1_smul, kaehler_r1_D]

theorem kaehler_cechDiff_D (s₀ : 𝒰.A0) (s₁ : 𝒰.A1) :
    𝒰.kaehler.cechDiff (KaehlerDifferential.D R 𝒰.A0 s₀, KaehlerDifferential.D R 𝒰.A1 s₁) =
      KaehlerDifferential.D R 𝒰.A01 (𝒰.structureSheaf.cechDiff (s₀, s₁)) := by
  erw [Sections.cechDiff_apply, Sections.cechDiff_apply, map_sub, kaehler_r1_D, kaehler_r0_D]
  change _ = (D R 𝒰.A01) (1 * 𝒰.ρ1 s₁) - (D R 𝒰.A01) (𝒰.ρ0 s₀)
  rw [one_mul]

end TwoChartCech.Cover

namespace AlgebraicGeometry.Scheme.TwoAffineOpenCover

open CategoryTheory CategoryTheory.Limits

variable {R : Type u} [CommRing R] {X : Scheme.{u}} (𝒱 : X.TwoAffineOpenCover) (c : X ⟶ Spec (.of
  R))

/-- The two-chart Čech section data for Kähler differentials. -/
abbrev kaehlerSections : TwoChartCech.Sections (𝒱.cover c) := (𝒱.cover c).kaehler

namespace HomOver

variable {S : Type u} [CommRing S] {τ : R →+* S} {𝒱} {c} {Y : Scheme.{u}} {𝒲 : Y.TwoAffineOpenCover}
  {c' : Y ⟶ Spec (.of S)} (f : HomOver τ 𝒱 c 𝒲 c')

open KaehlerDifferential

/-- Ring map on the first chart. -/
def ringHom0 : (𝒱.cover c).A0 →+* (𝒲.cover c').A0 :=
  (f.hom.appLE _ _ f.U0_le).hom

theorem ringHom0_apply (x : (𝒱.cover c).A0) : f.ringHom0 x = f.map0 x := rfl

theorem ringHom0_comp_algebraMap : f.ringHom0.comp (algebraMap R (𝒱.cover c).A0) = (algebraMap S
  (𝒲.cover c').A0).comp τ :=
  congrArg CommRingCat.Hom.hom (f.base_square f.U0_le)

/-- Pullback of differentials on the first chart. -/
def kaehlerMap0 := mapOfRingHom τ f.ringHom0 f.ringHom0_comp_algebraMap

theorem kaehlerMap0_smul_D (a s : (𝒱.cover c).A0) :
    f.kaehlerMap0 (a • KaehlerDifferential.D R _ s) = f.map0 a • KaehlerDifferential.D S _ (f.map0
      s) :=
  mapOfRingHom_smul_D _ _ f.ringHom0_comp_algebraMap a s

/-- Ring map on the second chart. -/
def ringHom1 : (𝒱.cover c).A1 →+* (𝒲.cover c').A1 :=
  (f.hom.appLE _ _ f.U1_le).hom

theorem ringHom1_apply (x : (𝒱.cover c).A1) : f.ringHom1 x = f.map1 x := rfl

theorem ringHom1_comp_algebraMap : f.ringHom1.comp (algebraMap R (𝒱.cover c).A1) = (algebraMap S
  (𝒲.cover c').A1).comp τ :=
  congrArg CommRingCat.Hom.hom (f.base_square f.U1_le)

/-- Pullback of differentials on the second chart. -/
def kaehlerMap1 := mapOfRingHom τ f.ringHom1 f.ringHom1_comp_algebraMap

theorem kaehlerMap1_smul_D (a s : (𝒱.cover c).A1) :
    f.kaehlerMap1 (a • KaehlerDifferential.D R _ s) = f.map1 a • KaehlerDifferential.D S _ (f.map1
      s) :=
  mapOfRingHom_smul_D _ _ f.ringHom1_comp_algebraMap a s

/-- Ring map on the intersection. -/
def ringHom01 : (𝒱.cover c).A01 →+* (𝒲.cover c').A01 :=
  (f.hom.appLE _ _ f.inf_le).hom

theorem ringHom01_apply (x : (𝒱.cover c).A01) : f.ringHom01 x = f.map01 x := rfl

theorem ringHom01_comp_algebraMap :
    f.ringHom01.comp (algebraMap R (𝒱.cover c).A01) = (algebraMap S (𝒲.cover c').A01).comp τ :=
  congrArg CommRingCat.Hom.hom (f.base_square f.inf_le)

/-- Pullback of differentials on the intersection. -/
def kaehlerMap01 := mapOfRingHom τ f.ringHom01 f.ringHom01_comp_algebraMap

theorem kaehlerMap01_smul_D (a s : (𝒱.cover c).A01) :
    f.kaehlerMap01 (a • KaehlerDifferential.D R _ s) = f.map01 a • KaehlerDifferential.D S _
      (f.map01 s) :=
  mapOfRingHom_smul_D _ _ f.ringHom01_comp_algebraMap a s

theorem kaehlerMap01_r0 (ω : Ω[(𝒱.cover c).A0⁄R]) :
    f.kaehlerMap01 ((𝒱.kaehlerSections c).r0 ω) = (𝒲.kaehlerSections c').r0 (f.kaehlerMap0 ω) := by
  induction ω using monomial_induction with
  | basic a b =>
    change f.kaehlerMap01 ((𝒱.cover c).kaehler.r0 _) =
      (𝒲.cover c').kaehler.r0 (f.kaehlerMap0 _)
    rw [TwoChartCech.Cover.kaehler_r0_smul_D, kaehlerMap01_smul_D,
      kaehlerMap0_smul_D, TwoChartCech.Cover.kaehler_r0_smul_D, map01_ρ0, map01_ρ0]
  | zero => simp only [map_zero]
  | sum x y hx hy => simp only [map_add, hx, hy]

theorem kaehlerMap01_r1 (ω : Ω[(𝒱.cover c).A1⁄R]) :
    f.kaehlerMap01 ((𝒱.kaehlerSections c).r1 ω) = (𝒲.kaehlerSections c').r1 (f.kaehlerMap1 ω) := by
  induction ω using monomial_induction with
  | basic a b =>
    change f.kaehlerMap01 ((𝒱.cover c).kaehler.r1 _) =
      (𝒲.cover c').kaehler.r1 (f.kaehlerMap1 _)
    rw [TwoChartCech.Cover.kaehler_r1_smul_D, kaehlerMap01_smul_D,
      kaehlerMap1_smul_D, TwoChartCech.Cover.kaehler_r1_smul_D, map01_ρ1, map01_ρ1]
  | zero => simp only [map_zero]
  | sum x y hx hy => simp only [map_add, hx, hy]

/-- Transport the diagram of differentials. -/
def onForms : TwoChartCech.Transport τ (𝒱.kaehlerSections c) (𝒲.kaehlerSections c') :=
  ⟨f.kaehlerMap0, f.kaehlerMap1, f.kaehlerMap01, f.kaehlerMap01_r0, f.kaehlerMap01_r1⟩

theorem kaehlerMap01_cechDiff (s : Ω[(𝒱.cover c).A0⁄R] × Ω[(𝒱.cover c).A1⁄R]) :
    f.kaehlerMap01 ((𝒱.kaehlerSections c).cechDiff s) =
      (𝒲.kaehlerSections c').cechDiff (f.kaehlerMap0 s.1, f.kaehlerMap1 s.2) :=
  f.onForms.compatible s

theorem range_kaehler_cechDiff_le_comap :
    LinearMap.range (𝒱.kaehlerSections c).cechDiff ≤
      (LinearMap.range (𝒲.kaehlerSections c').cechDiff).comap f.kaehlerMap01 :=
  f.onForms.boundaries

/-- Induced map on global differentials. -/
def kaehlerH0map := f.onForms.onH0
/-- Induced map on first cohomology. -/
def kaehlerH1map := f.onForms.onH1

theorem kaehlerMap_mem_H0 (x : (𝒱.kaehlerSections c).H0) :
    (f.kaehlerMap0 x.val.1, f.kaehlerMap1 x.val.2) ∈ (𝒲.kaehlerSections c').H0 :=
  (f.kaehlerH0map x).property

theorem kaehlerH1map_mk (η : Ω[(𝒱.cover c).A01⁄R]) :
    f.kaehlerH1map (Submodule.Quotient.mk η) = Submodule.Quotient.mk (f.kaehlerMap01 η) := rfl

section Functoriality

variable {τ' : R →+* S} {T : Type u} [CommRing T] {υ : S →+* T} {Z : Scheme.{u}} {𝒳 :
  Z.TwoAffineOpenCover}
  {c'' : Z ⟶ Spec (.of T)}

theorem id_appLE (U : X.Opens) (h : U ≤ (𝟙 X : X ⟶ X) ⁻¹ᵁ U) : (𝟙 X : X ⟶ X).appLE U U h = 𝟙 _ :=
  identity_restriction U

theorem kaehlerMap0_congr {f : HomOver τ 𝒱 c 𝒲 c'} {g : HomOver τ' 𝒱 c 𝒲 c'} (hfg : f.hom = g.hom)
    (ω : Ω[(𝒱.cover c).A0⁄R]) : f.kaehlerMap0 ω = g.kaehlerMap0 ω :=
  mapOfRingHom_congr (φ := f.ringHom0) (φ' := g.ringHom0)
    (congrArg CommRingCat.Hom.hom (same_app hfg f.U0_le g.U0_le))
    f.ringHom0_comp_algebraMap g.ringHom0_comp_algebraMap ω

theorem id_ringHom0 : (HomOver.id 𝒱 c).ringHom0 = RingHom.id _ :=
  congrArg CommRingCat.Hom.hom (identity_restriction 𝒱.U0)

theorem comp_ringHom0 (g : HomOver υ 𝒲 c' 𝒳 c'') (f : HomOver τ 𝒱 c 𝒲 c') :
    (g.comp f).ringHom0 = g.ringHom0.comp f.ringHom0 :=
  congrArg CommRingCat.Hom.hom
    (g.hom.appLE_comp_appLE f.hom _ _ _ f.U0_le g.U0_le).symm

theorem id_kaehlerMap0 (ω : Ω[(𝒱.cover c).A0⁄R]) : (HomOver.id 𝒱 c).kaehlerMap0 ω = ω := by
  induction ω using monomial_induction with
  | basic a b =>
    simp only [kaehlerMap0_smul_D, ← ringHom0_apply, id_ringHom0, RingHom.id_apply]
  | zero => exact map_zero _
  | sum x y hx hy => rw [map_add, hx, hy]

theorem comp_kaehlerMap0 (g : HomOver υ 𝒲 c' 𝒳 c'') (f : HomOver τ 𝒱 c 𝒲 c') (ω : Ω[(𝒱.cover
  c).A0⁄R]) :
    (g.comp f).kaehlerMap0 ω = g.kaehlerMap0 (f.kaehlerMap0 ω) := by
  induction ω using monomial_induction with
  | basic a b =>
    simp only [kaehlerMap0_smul_D, ← ringHom0_apply, comp_ringHom0, RingHom.comp_apply]
  | zero => simp only [map_zero]
  | sum x y hx hy => simp only [map_add, hx, hy]

theorem kaehlerMap1_congr {f : HomOver τ 𝒱 c 𝒲 c'} {g : HomOver τ' 𝒱 c 𝒲 c'} (hfg : f.hom = g.hom)
    (ω : Ω[(𝒱.cover c).A1⁄R]) : f.kaehlerMap1 ω = g.kaehlerMap1 ω :=
  mapOfRingHom_congr (φ := f.ringHom1) (φ' := g.ringHom1)
    (congrArg CommRingCat.Hom.hom (same_app hfg f.U1_le g.U1_le))
    f.ringHom1_comp_algebraMap g.ringHom1_comp_algebraMap ω

theorem id_ringHom1 : (HomOver.id 𝒱 c).ringHom1 = RingHom.id _ :=
  congrArg CommRingCat.Hom.hom (identity_restriction 𝒱.U1)

theorem comp_ringHom1 (g : HomOver υ 𝒲 c' 𝒳 c'') (f : HomOver τ 𝒱 c 𝒲 c') :
    (g.comp f).ringHom1 = g.ringHom1.comp f.ringHom1 :=
  congrArg CommRingCat.Hom.hom
    (g.hom.appLE_comp_appLE f.hom _ _ _ f.U1_le g.U1_le).symm

theorem id_kaehlerMap1 (ω : Ω[(𝒱.cover c).A1⁄R]) : (HomOver.id 𝒱 c).kaehlerMap1 ω = ω := by
  induction ω using monomial_induction with
  | basic a b =>
    simp only [kaehlerMap1_smul_D, ← ringHom1_apply, id_ringHom1, RingHom.id_apply]
  | zero => exact map_zero _
  | sum x y hx hy => rw [map_add, hx, hy]

theorem comp_kaehlerMap1 (g : HomOver υ 𝒲 c' 𝒳 c'') (f : HomOver τ 𝒱 c 𝒲 c') (ω : Ω[(𝒱.cover
  c).A1⁄R]) :
    (g.comp f).kaehlerMap1 ω = g.kaehlerMap1 (f.kaehlerMap1 ω) := by
  induction ω using monomial_induction with
  | basic a b =>
    simp only [kaehlerMap1_smul_D, ← ringHom1_apply, comp_ringHom1, RingHom.comp_apply]
  | zero => simp only [map_zero]
  | sum x y hx hy => simp only [map_add, hx, hy]

theorem kaehlerMap01_congr {f : HomOver τ 𝒱 c 𝒲 c'} {g : HomOver τ' 𝒱 c 𝒲 c'} (hfg : f.hom = g.hom)
    (ω : Ω[(𝒱.cover c).A01⁄R]) : f.kaehlerMap01 ω = g.kaehlerMap01 ω :=
  mapOfRingHom_congr (φ := f.ringHom01) (φ' := g.ringHom01)
    (congrArg CommRingCat.Hom.hom (same_app hfg f.inf_le g.inf_le))
    f.ringHom01_comp_algebraMap g.ringHom01_comp_algebraMap ω

theorem id_ringHom01 : (HomOver.id 𝒱 c).ringHom01 = RingHom.id _ :=
  congrArg CommRingCat.Hom.hom (identity_restriction (𝒱.U0 ⊓ 𝒱.U1))

theorem comp_ringHom01 (g : HomOver υ 𝒲 c' 𝒳 c'') (f : HomOver τ 𝒱 c 𝒲 c') :
    (g.comp f).ringHom01 = g.ringHom01.comp f.ringHom01 :=
  congrArg CommRingCat.Hom.hom
    (g.hom.appLE_comp_appLE f.hom _ _ _ f.inf_le g.inf_le).symm

theorem id_kaehlerMap01 (ω : Ω[(𝒱.cover c).A01⁄R]) : (HomOver.id 𝒱 c).kaehlerMap01 ω = ω := by
  induction ω using monomial_induction with
  | basic a b =>
    simp only [kaehlerMap01_smul_D, ← ringHom01_apply, id_ringHom01, RingHom.id_apply]
  | zero => exact map_zero _
  | sum x y hx hy => rw [map_add, hx, hy]

theorem comp_kaehlerMap01 (g : HomOver υ 𝒲 c' 𝒳 c'') (f : HomOver τ 𝒱 c 𝒲 c') (ω : Ω[(𝒱.cover
  c).A01⁄R]) :
    (g.comp f).kaehlerMap01 ω = g.kaehlerMap01 (f.kaehlerMap01 ω) := by
  induction ω using monomial_induction with
  | basic a b =>
    simp only [kaehlerMap01_smul_D, ← ringHom01_apply, comp_ringHom01, RingHom.comp_apply]
  | zero => simp only [map_zero]
  | sum x y hx hy => simp only [map_add, hx, hy]

theorem kaehlerH0map_congr {f : HomOver τ 𝒱 c 𝒲 c'} {g : HomOver τ' 𝒱 c 𝒲 c'} (hfg : f.hom = g.hom)
    (x : (𝒱.kaehlerSections c).H0) : f.kaehlerH0map x = g.kaehlerH0map x := by
  apply Subtype.ext
  exact Prod.ext (kaehlerMap0_congr hfg _) (kaehlerMap1_congr hfg _)

theorem kaehlerH1map_congr {f : HomOver τ 𝒱 c 𝒲 c'} {g : HomOver τ' 𝒱 c 𝒲 c'} (hfg : f.hom = g.hom)
    (x : (𝒱.kaehlerSections c).H1) : f.kaehlerH1map x = g.kaehlerH1map x := by
  induction x using Submodule.Quotient.induction_on with
  | H y =>
    erw [kaehlerH1map_mk, kaehlerH1map_mk, kaehlerMap01_congr hfg]

theorem id_kaehlerH0map (x : (𝒱.kaehlerSections c).H0) : (HomOver.id 𝒱 c).kaehlerH0map x = x := by
  apply Subtype.ext
  exact Prod.ext (id_kaehlerMap0 _) (id_kaehlerMap1 _)

theorem id_kaehlerH1map (x : (𝒱.kaehlerSections c).H1) : (HomOver.id 𝒱 c).kaehlerH1map x = x := by
  induction x using Submodule.Quotient.induction_on with
  | H y =>
    erw [kaehlerH1map_mk, id_kaehlerMap01]

theorem comp_kaehlerH0map (g : HomOver υ 𝒲 c' 𝒳 c'') (f : HomOver τ 𝒱 c 𝒲 c') (x :
  (𝒱.kaehlerSections c).H0) :
    (g.comp f).kaehlerH0map x = g.kaehlerH0map (f.kaehlerH0map x) := by
  apply Subtype.ext
  exact Prod.ext (comp_kaehlerMap0 g f _) (comp_kaehlerMap1 g f _)

theorem comp_kaehlerH1map (g : HomOver υ 𝒲 c' 𝒳 c'') (f : HomOver τ 𝒱 c 𝒲 c') (x :
  (𝒱.kaehlerSections c).H1) :
    (g.comp f).kaehlerH1map x = g.kaehlerH1map (f.kaehlerH1map x) := by
  induction x using Submodule.Quotient.induction_on with
  | H y =>
    exact congrArg (fun z => Submodule.Quotient.mk z) (comp_kaehlerMap01 g f y)

end Functoriality

end HomOver

section BaseChange

variable (A : Type u) [CommRing A] [Algebra R A] {B : Type u} [CommRing B] [Algebra R B]

/-- Base change of global differentials. -/
abbrev kaehlerH0baseChangeMap :
    (𝒱.kaehlerSections c).H0 →ₛₗ[algebraMap R A]
      ((𝒱.pullback c A).kaehlerSections (pullback.snd c (specMap R A))).H0 :=
  (HomOver.baseChange 𝒱 c A).kaehlerH0map

/-- Base change of first cohomology. -/
abbrev kaehlerH1baseChangeMap :
    (𝒱.kaehlerSections c).H1 →ₛₗ[algebraMap R A]
      ((𝒱.pullback c A).kaehlerSections (pullback.snd c (specMap R A))).H1 :=
  (HomOver.baseChange 𝒱 c A).kaehlerH1map

variable {A} in
/-- Transition map on global differentials. -/
abbrev kaehlerH0stageMap (g : A →ₐ[R] B) :
    ((𝒱.pullback c A).kaehlerSections (pullback.snd c (specMap R A))).H0 →ₛₗ[g.toRingHom]
      ((𝒱.pullback c B).kaehlerSections (pullback.snd c (specMap R B))).H0 :=
  (HomOver.stage 𝒱 c g).kaehlerH0map

variable {A} in
/-- Transition map on first cohomology. -/
abbrev kaehlerH1stageMap (g : A →ₐ[R] B) :
    ((𝒱.pullback c A).kaehlerSections (pullback.snd c (specMap R A))).H1 →ₛₗ[g.toRingHom]
      ((𝒱.pullback c B).kaehlerSections (pullback.snd c (specMap R B))).H1 :=
  (HomOver.stage 𝒱 c g).kaehlerH1map

variable {A} {B' : Type u} [CommRing B'] [Algebra R B']

theorem stage_comp_baseChange_hom (g : A →ₐ[R] B) :
    ((HomOver.stage 𝒱 c g).comp (HomOver.baseChange 𝒱 c A)).hom = (HomOver.baseChange 𝒱 c B).hom :=
  stage_fst 𝒱 c g

theorem stage_id_hom :
    (HomOver.stage 𝒱 c (AlgHom.id R A)).hom = (HomOver.id (𝒱.pullback c A) (pullback.snd c
      (specMap R A))).hom :=
  stage_identity 𝒱 c

theorem stage_comp_stage_hom (g : A →ₐ[R] B) (g' : B →ₐ[R] B') :
    ((HomOver.stage 𝒱 c g').comp (HomOver.stage 𝒱 c g)).hom = (HomOver.stage 𝒱 c (g'.comp g)).hom
      :=
  stage_composite 𝒱 c g g'

theorem kaehlerH0stageMap_kaehlerH0baseChangeMap (g : A →ₐ[R] B) (x : (𝒱.kaehlerSections c).H0) :
    kaehlerH0stageMap 𝒱 c g (kaehlerH0baseChangeMap 𝒱 c A x) = kaehlerH0baseChangeMap 𝒱 c B x :=
  (HomOver.comp_kaehlerH0map (HomOver.stage 𝒱 c g) (HomOver.baseChange 𝒱 c A) x).symm.trans
    (HomOver.kaehlerH0map_congr (stage_comp_baseChange_hom 𝒱 c g) x)

theorem kaehlerH0stageMap_id (x : ((𝒱.pullback c A).kaehlerSections (pullback.snd c (specMap R
  A))).H0) :
    kaehlerH0stageMap 𝒱 c (AlgHom.id R A) x = x := by
  exact (HomOver.kaehlerH0map_congr (stage_id_hom 𝒱 c) x).trans (HomOver.id_kaehlerH0map x)

theorem kaehlerH0stageMap_comp (g : A →ₐ[R] B) (g' : B →ₐ[R] B')
    (x : ((𝒱.pullback c A).kaehlerSections (pullback.snd c (specMap R A))).H0) :
    kaehlerH0stageMap 𝒱 c g' (kaehlerH0stageMap 𝒱 c g x) = kaehlerH0stageMap 𝒱 c (g'.comp g) x :=
  (HomOver.comp_kaehlerH0map (HomOver.stage 𝒱 c g') (HomOver.stage 𝒱 c g) x).symm.trans
    (HomOver.kaehlerH0map_congr (stage_comp_stage_hom 𝒱 c g g') x)

theorem kaehlerH1stageMap_kaehlerH1baseChangeMap (g : A →ₐ[R] B) (x : (𝒱.kaehlerSections c).H1) :
    kaehlerH1stageMap 𝒱 c g (kaehlerH1baseChangeMap 𝒱 c A x) = kaehlerH1baseChangeMap 𝒱 c B x :=
  (HomOver.comp_kaehlerH1map (HomOver.stage 𝒱 c g) (HomOver.baseChange 𝒱 c A) x).symm.trans
    (HomOver.kaehlerH1map_congr (stage_comp_baseChange_hom 𝒱 c g) x)

theorem kaehlerH1stageMap_id (x : ((𝒱.pullback c A).kaehlerSections (pullback.snd c (specMap R
  A))).H1) :
    kaehlerH1stageMap 𝒱 c (AlgHom.id R A) x = x := by
  exact (HomOver.kaehlerH1map_congr (stage_id_hom 𝒱 c) x).trans (HomOver.id_kaehlerH1map x)

theorem kaehlerH1stageMap_comp (g : A →ₐ[R] B) (g' : B →ₐ[R] B')
    (x : ((𝒱.pullback c A).kaehlerSections (pullback.snd c (specMap R A))).H1) :
    kaehlerH1stageMap 𝒱 c g' (kaehlerH1stageMap 𝒱 c g x) = kaehlerH1stageMap 𝒱 c (g'.comp g) x :=
  (HomOver.comp_kaehlerH1map (HomOver.stage 𝒱 c g') (HomOver.stage 𝒱 c g) x).symm.trans
    (HomOver.kaehlerH1map_congr (stage_comp_stage_hom 𝒱 c g g') x)

end BaseChange

end AlgebraicGeometry.Scheme.TwoAffineOpenCover

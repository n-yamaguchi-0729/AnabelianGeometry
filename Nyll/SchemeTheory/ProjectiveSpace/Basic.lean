/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import StacksFrontier.AlgebraicGeometry.ProjPolyChart.Cover
public import StacksFrontier.RingTheory.GradedAlgebra.SymmetricAway.DegreeOneChart
public import Mathlib.Algebra.MvPolynomial.Division
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Functor
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.MvPolynomial.Ideal

/-!
# Projective space and its standard charts

Projective space is constructed from graded polynomial rings together with its standard
affine charts, maps and fibre products. Chow data records the resulting projective
compactification constructions.
-/

open Stacks.AlgebraicGeometry.ProjPolyChart (coeffGradedHom)

open Stacks.AlgebraicGeometry.ProjPolyChart (X_mem_one irrelevant_le_map_coeffGradedHom)

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits TopologicalSpace MvPolynomial HomogeneousLocalization

namespace AlgebraicGeometry

attribute [local instance] MvPolynomial.gradedAlgebra

namespace ProjSpace

section Charts

open Stacks.SymmetricAway

variable (R : Type u) [CommRing R] (n : ℕ)

local notation "𝒜" => homogeneousSubmodule (Fin (n + 1)) R

/-- Use the canonical coefficient isomorphism of the symmetric algebra. -/
def grad0Equiv : R ≃+* (𝒜 0) :=
  gradeZeroRingEquiv R (Fin (n + 1))

theorem grad0Equiv_val (r : R) : (grad0Equiv R n r).val = C r := rfl

/-- The structural morphism, with degree zero identified with the original base. -/
def π : Proj 𝒜 ⟶ Spec (.of R) :=
  Proj.toSpecZero 𝒜 ≫ Spec.map (CommRingCat.ofHom (grad0Equiv R n).toRingHom)

instance finiteType_mvPolynomial :
    Algebra.FiniteType (𝒜 0) (MvPolynomial (Fin (n + 1)) R) := by
  classical
  exact ⟨⟨Finset.univ.image X, by
    rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]
    exact adjoin_range_X_gradeZero R _⟩⟩

instance isProper_π : IsProper (π R n) := by
  exact inferInstanceAs (IsProper (Proj.toSpecZero 𝒜 ≫
    Spec.map (grad0Equiv R n).toCommRingCatIso.hom))

instance algebraAway (i : Fin (n + 1)) : Algebra R (Away 𝒜 (X i)) :=
  algebraChartRing i

theorem awayι_comp_π (i : Fin (n + 1)) :
    Proj.awayι 𝒜 (X i) (X_mem_one R n i) one_pos ≫ π R n =
      Spec.map (CommRingCat.ofHom (algebraMap R (Away 𝒜 (X i)))) := by
  rw [π, ← Category.assoc, Proj.awayι_toSpecZero, ← Spec.map_comp]
  rfl

/-- The full chart map takes the denominator coordinate to one. -/
def ratio (i k : Fin (n + 1)) : Away 𝒜 (X i) :=
  Away.mk 𝒜 (X_mem_one R n i) 1 (X k)
    (Stacks.AlgebraicGeometry.ProjPolyChart.X_mem_smul R n k)

theorem ratio_self (i : Fin (n + 1)) : ratio R n i i = 1 :=
  mkChart_X_self i

theorem awayMk_monomial (i : Fin (n + 1)) (d : ℕ)
    (e : Fin (n + 1) →₀ ℕ) (hd : e.degree = d) (r : R)
    (hm : MvPolynomial.monomial e r ∈ 𝒜 (d • 1)) :
    Away.mk 𝒜 (X_mem_one R n i) d (MvPolynomial.monomial e r) hm =
      algebraMap R _ r * ∏ j, (ratio R n i j) ^ (e j) := by
  subst d
  have h : monomial e r ∈ 𝒜 e.degree := (mem_homogeneousSubmodule _ _).mpr
    (isHomogeneous_monomial _ rfl)
  change mkChart i e.degree (monomial e r) h = _
  rw [← toChartFull_eq_mkChart, monomial_eq, Finsupp.prod_pow e fun j => X j]
  simp only [map_mul, map_prod, map_pow, toChartFull_C, toChartFull_X]
  rfl

theorem adjoin_range_ratio (i : Fin (n + 1)) :
    Algebra.adjoin R (Set.range (ratio R n i)) = ⊤ := by
  rw [Algebra.adjoin_range_eq_range_aeval, AlgHom.range_eq_top]
  intro x
  obtain ⟨d, p, hp, rfl⟩ := Away.mk_surjective 𝒜 (X_mem_one R n i) x
  have h : p ∈ 𝒜 d := by simpa only [smul_eq_mul, mul_one] using hp
  exact ⟨p, toChartFull_eq_mkChart i d p h⟩

end Charts

section ProdOver

/-- A finite family of proper maps with its product over the common target.
The projection equations and simultaneous lifting are part of the construction. -/
structure ProperProduct {S : Scheme.{u}} {m : ℕ} {Y : Fin m → Scheme.{u}}
    (f : ∀ i, Y i ⟶ S) where
  /-- The product scheme. -/
  obj : Scheme.{u}
  /-- The structure map to the base. -/
  base : obj ⟶ S
  /-- Properness of the structure map. -/
  proper : IsProper base
  /-- The projections to the factors. -/
  proj : ∀ i, obj ⟶ Y i
  /-- Each projection preserves the structure map. -/
  over : ∀ i, proj i ≫ f i = base
  /-- Lift a compatible family of maps to a map to the product. -/
  lift : ∀ {X : Scheme.{u}} (s : X ⟶ S) (g : ∀ i, X ⟶ Y i), (∀ i, g i ≫ f i = s) →
    ∃ l : X ⟶ obj, l ≫ base = s ∧ ∀ i, l ≫ proj i = g i

/-- Adjoin one factor by pulling its structure map back along the product
of the remaining factors. The empty family has the base as its product. -/
def makeProperProduct {S : Scheme.{u}} {m : ℕ} {Y : Fin m → Scheme.{u}}
    (f : ∀ i, Y i ⟶ S) (hf : ∀ i, IsProper (f i)) : ProperProduct f := by
  induction m with
  | zero =>
    refine ⟨S, 𝟙 S, inferInstance, fun i => i.elim0, fun i => i.elim0, ?_⟩
    exact fun s _ _ => ⟨s, Category.comp_id s, fun i => i.elim0⟩
  | succ m ih =>
    let t := ih (Y := fun i => Y i.succ) (fun i => f i.succ) (fun i => hf i.succ)
    let P := pullback (f 0) t.base
    let a : P ⟶ Y 0 := pullback.fst _ _
    let b : P ⟶ t.obj := pullback.snd _ _
    let legs : ∀ i, P ⟶ Y i :=
      Fin.cases (motive := fun i => P ⟶ Y i) a (fun i => b ≫ t.proj i)
    have : IsProper t.base := t.proper
    have : IsProper (f 0) := hf 0
    have ha : IsProper a := inferInstanceAs (IsProper (pullback.fst (f 0) t.base))
    refine ⟨P, a ≫ f 0, inferInstance, legs, ?_, ?_⟩
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · rfl
      · change (b ≫ t.proj j) ≫ f j.succ = _
        rw [Category.assoc, t.over]
        exact (pullback.condition (f := f 0) (g := t.base)).symm
    · intro X s g hg
      obtain ⟨l, hl, projections⟩ := t.lift s (fun i => g i.succ) (fun i => hg i.succ)
      let u := pullback.lift (g 0) l ((hg 0).trans hl.symm)
      have first : u ≫ a = g 0 := pullback.lift_fst _ _ _
      have rest : u ≫ b = l := pullback.lift_snd _ _ _
      refine ⟨u, by rw [← Category.assoc, first, hg], fun i => ?_⟩
      refine Fin.cases first (fun j => ?_) i
      change u ≫ b ≫ t.proj j = _
      rw [← Category.assoc, rest]
      exact projections j

variable (R : Type u) [CommRing R] {m : ℕ} (e : Fin m → ℕ)

/-- The product of the given projective spaces, with its structure maps. -/
def factors := makeProperProduct (fun i => π R (e i)) (fun _ => inferInstance)

/-- The product of the indicated projective spaces. -/
abbrev prodOver := (factors R e).obj
/-- The structure map of the product. -/
abbrev prodOverπ := (factors R e).base
/-- The projection to a projective factor. -/
abbrev prodPr := (factors R e).proj

theorem isProper_prodOverπ : IsProper (prodOverπ R e) := (factors R e).proper

instance instIsProperProdOverπ : IsProper (prodOverπ R e) := isProper_prodOverπ R e

theorem prodPr_comp_π (k : Fin m) :
    prodPr R e k ≫ π R (e k) = prodOverπ R e :=
  (factors R e).over k

variable {X : Scheme.{u}} (s : X ⟶ Spec (.of R))

/-- Lift a family of points with common image in the base. -/
def prodLift {m : ℕ} (e : Fin m → ℕ)
    (g : ∀ k, X ⟶ Proj (homogeneousSubmodule (Fin (e k + 1)) R))
    (hg : ∀ k, g k ≫ π R (e k) = s) : X ⟶ prodOver R e :=
  ((factors R e).lift s g hg).choose

theorem prodLift_comp_prodOverπ {m : ℕ} (e : Fin m → ℕ)
    (g : ∀ k, X ⟶ Proj (homogeneousSubmodule (Fin (e k + 1)) R))
    (hg : ∀ k, g k ≫ π R (e k) = s) :
    prodLift R s e g hg ≫ prodOverπ R e = s :=
  ((factors R e).lift s g hg).choose_spec.1

theorem prodLift_comp_prodPr {m : ℕ} (e : Fin m → ℕ)
    (g : ∀ k, X ⟶ Proj (homogeneousSubmodule (Fin (e k + 1)) R))
    (hg : ∀ k, g k ≫ π R (e k) = s) (k : Fin m) :
    prodLift R s e g hg ≫ prodPr R e k = g k :=
  ((factors R e).lift s g hg).choose_spec.2 k

end ProdOver

section MapGraded

variable (R : Type u) [CommRing R] (A : Type u) [CommRing A] [Algebra R A] (n : ℕ)

local notation "𝒜R" => MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R
local notation "𝒜A" => MvPolynomial.homogeneousSubmodule (Fin (n + 1)) A

/-- The morphism of projective spaces induced by extending the coefficient ring. -/
def map : Proj 𝒜A ⟶ Proj 𝒜R :=
  Proj.map (coeffGradedHom R n (algebraMap R A)) (irrelevant_le_map_coeffGradedHom R n
    (algebraMap R A))

end MapGraded

end ProjSpace

/-- Data unchanged by replacing the ambient space of a projective embedding. -/
structure ChowModificationData (V : Scheme.{u}) where
  /-- The modifying scheme. -/
  V' : Scheme.{u}
  /-- The morphism to the original scheme. -/
  p : V' ⟶ V
  /-- The open locus chosen for the modification. -/
  U : V.Opens
  /-- The chosen open is dense. -/
  hU_dense : Dense (U : Set V)

variable {R : Type u} [CommRing R] {V : Scheme.{u}} (π : V ⟶ Spec (.of R))

/-- A modification embedded over the base in a finite product. -/
structure ChowDatum extends ChowModificationData V where
  /-- The number of projective factors. -/
  m : ℕ
  /-- The relative dimension of each factor. -/
  e : Fin m → ℕ
  /-- The embedding into the product. -/
  ι : V' ⟶ ProjSpace.prodOver R e
  /-- The modification morphism is proper. -/
  hp_proper : IsProper p
  /-- The embedding is a closed immersion. -/
  hι_closed : IsClosedImmersion ι
  /-- The embedding is over the base. -/
  hover : ι ≫ ProjSpace.prodOverπ R e = p ≫ π
  /-- The modification is an isomorphism over the chosen open. -/
  hp_isoU : IsIso (pullback.snd p U.ι)

/-- A modification embedded over the base in one projective space. -/
structure ChowDatumProj extends ChowModificationData V where
  /-- The dimension of the ambient projective space. -/
  Nd : ℕ
  /-- The embedding into projective space. -/
  ιN : V' ⟶ Proj (homogeneousSubmodule (Fin (Nd + 1)) R)
  /-- The modification morphism is proper. -/
  hp_proper : IsProper p
  /-- The embedding is a closed immersion. -/
  hιN_closed : IsClosedImmersion ιN
  /-- The embedding is over the base. -/
  hoverN : ιN ≫ ProjSpace.π R Nd = p ≫ π
  /-- The modification is an isomorphism over the chosen open. -/
  hp_isoU : IsIso (pullback.snd p U.ι)

attribute [instance] ChowDatum.hp_proper ChowDatum.hι_closed ChowDatum.hp_isoU
  ChowDatumProj.hp_proper ChowDatumProj.hιN_closed ChowDatumProj.hp_isoU

end AlgebraicGeometry
end

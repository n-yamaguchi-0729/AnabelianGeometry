/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.Cover.Open
public import Nyll.SchemeTheory.Cohomology.Cech.TwoAffineOpenCover
public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.Algebra.Module.Submodule.Equiv
public import Mathlib.RingTheory.Finiteness.Basic
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.LinearAlgebra.Pi
public import StacksFrontier.Topology.Sheaves.Cohomology.CechKunneth.Complex
public import Nyll.SchemeTheory.Cohomology.Cech.TwoChartCech
public import StacksFrontier.Topology.Sheaves.Cohomology.Cech.AlternatingCochainGroups
public import Nyll.SchemeTheory.Cohomology.Cech.LinearConnectingMap

public import Nyll.SchemeTheory.HomologicalAlgebra.LinearCochainEquiv
public import StacksFrontier.AlgebraicGeometry.CartierComplementDense.Basic
public import StacksFrontier.AlgebraicGeometry.Morphisms.QuasiSeparated.LocalizedRestriction

/-!
# Cech cochains for an ordered affine cover

Finite ordered affine covers index increasing tuples of charts and their intersections.
For a presheaf of modules over the structure sheaf, this file constructs cochains and
the alternating restriction differential, and defines the associated cohomology modules
and finiteness, coherence, quasicoherence, and support properties.
-/

@[expose] public section

noncomputable section

universe u

open Stacks.AlgebraicGeometry.CartierComplementDense (res_trans)

namespace AlgebraicGeometry

open CategoryTheory Opposite TopologicalSpace

/-- A finite family of opens with a linearly ordered index type. -/
structure Scheme.OrderedOpenFamily (V : Scheme.{u}) where
  /-- The finite ordered type of chart indices. -/
  ι : Type u
  /-- The finite enumeration of the chart indices. -/
  [instFintype : Fintype ι]
  /-- The linear order used to orient Cech simplices. -/
  [instLinearOrder : LinearOrder ι]
  /-- The open subset assigned to each chart index. -/
  U : ι → V.Opens

attribute [instance] Scheme.OrderedOpenFamily.instFintype Scheme.OrderedOpenFamily.instLinearOrder

namespace Scheme.OrderedOpenFamily

variable {V : Scheme.{u}} (K : V.OrderedOpenFamily)

/-- Strictly increasing tuples of `i + 1` chart indices. -/
def Idx (i : ℕ) : Type u := CechCochains.OrdIndex (I := K.ι) i

/-- There are no increasing tuples once the degree reaches the number of cover members. -/
theorem isEmpty_idx_of_card_le {i : ℕ} (hi : Fintype.card K.ι ≤ i) : IsEmpty (K.Idx i) :=
  ⟨fun s => by
    have bound := (Fintype.card_le_of_injective s.val s.property.injective).trans hi
    rw [Fintype.card_fin] at bound
    exact Nat.not_succ_le_self i bound⟩

instance instFintypeIdx (i : ℕ) : Fintype (K.Idx i) := Subtype.fintype _

instance instDecidableEqIdx (i : ℕ) : DecidableEq (K.Idx i) := Classical.decEq _

/-- The intersection of the open subsets indexed by a Cech simplex. -/
def inter {i : ℕ} (s : K.Idx i) : V.Opens :=
  CechCochains.inter (X := TopCat.of V) K.U s.val

/-- The face obtained by deleting the `j`-th vertex of a Cech simplex. -/
def face {i : ℕ} (s : K.Idx (i + 1)) (j : Fin (i + 2)) : K.Idx i :=
  ⟨s.val ∘ Fin.succAbove j, CechCochains.strictMono_omit s.property j⟩

theorem inter_le {i : ℕ} (s : K.Idx i) (j : Fin (i + 1)) : K.inter s ≤ K.U (s.val j) := iInf_le _ j

end Scheme.OrderedOpenFamily

/-- An ordered family of affine opens covering the whole scheme. -/
structure Scheme.OrderedAffineCover (V : Scheme.{u}) extends Scheme.OrderedOpenFamily V where
  /-- Each indexed open subset is affine. -/
  isAffineOpen : ∀ i, IsAffineOpen (U i)
  /-- The indexed open subsets cover the whole scheme. -/
  iSup_eq_top : ⨆ i, U i = ⊤

namespace Scheme.OrderedAffineCover

/-- Take the finite subcover of the canonical family and order its indices. -/
def ofCompact (X : Scheme.{u}) [CompactSpace X] : X.OrderedAffineCover :=
  let charts := X.affineCover.finiteSubcover
  let e := Fintype.equivFin X.affineCover.finiteSubcover.I₀
  { ι := X.affineCover.finiteSubcover.I₀
    instLinearOrder := LinearOrder.lift' e e.injective
    U := fun i => (charts.f i).opensRange
    isAffineOpen := fun i => isAffineOpen_opensRange (charts.f i)
    iSup_eq_top := charts.iSup_opensRange }

variable (V : Scheme.{u}) in
/-- The singleton affine open cover whose only open subset is the whole affine scheme. -/
def ofAffine [IsAffine V] : V.OrderedAffineCover where
  ι := PUnit.{u + 1}
  U _ := ⊤
  isAffineOpen _ := isAffineOpen_top V
  iSup_eq_top := iSup_const

end Scheme.OrderedAffineCover

namespace Scheme.TwoAffineOpenCover

variable {X : Scheme.{u}} (𝒱 : X.TwoAffineOpenCover)

/-- The ordered affine cover associated to two affine opens, indexed by `ULift (Fin 2)`. -/
def toOrderedAffineCover : X.OrderedAffineCover where
  ι := ULift.{u} (Fin 2)
  instLinearOrder := LinearOrder.lift' ULift.down ULift.down_injective
  U i := ![𝒱.U0, 𝒱.U1] i.down
  isAffineOpen i := by
    generalize i.down = k
    fin_cases k
    · exact 𝒱.isAffineOpen_U0
    · exact 𝒱.isAffineOpen_U1
  iSup_eq_top := by
    let U := fun i : ULift.{u} (Fin 2) => ![𝒱.U0, 𝒱.U1] i.down
    have incl : 𝒱.U0 ⊔ 𝒱.U1 ≤ ⨆ i, U i :=
      sup_le (le_iSup U ⟨0⟩) (le_iSup U ⟨1⟩)
    exact top_unique (𝒱.sup_eq_top.ge.trans incl)

end Scheme.TwoAffineOpenCover

/-- A presheaf of modules over the structure sheaf of `V`, with compatible actions of `R`
induced by `π`. -/
structure OModulePresheaf {R : Type u} [CommRing R] {V : Scheme.{u}} (π : V ⟶ Spec (.of R)) where
  /-- The module of sections assigned to an open subset. -/
  obj : V.Opens → Type u
  /-- The additive commutative group structure on each section module. -/
  [addCommGroup : ∀ U, AddCommGroup (obj U)]
  /-- The module structure over `R` on each section module. -/
  [module : ∀ U, Module R (obj U)]
  /-- The action of structure sheaf sections on the module over each open subset. -/
  [moduleSections : ∀ U, Module Γ(V, U) (obj U)]
  /-- Compatibility of the action of `R` with the structure sheaf action defined through `π`. -/
  [isScalarTower : ∀ U, letI := Scheme.TwoAffineOpenCover.algebraOfHom π U
    IsScalarTower R Γ(V, U) (obj U)]
  /-- The restriction map, linear over `R`, along an inclusion of open subsets. -/
  res : ∀ {U U' : V.Opens}, U ≤ U' → obj U' →ₗ[R] obj U
  /-- Restriction is compatible with restricting structure sheaf scalars. -/
  res_smul : ∀ {U U' : V.Opens} (h : U ≤ U') (a : Γ(V, U')) (x : obj U'),
    res h (a • x) = (V.presheaf.map (homOfLE h).op).hom a • res h x
  /-- Restriction along the identity inclusion is the identity. -/
  res_refl : ∀ U, res (le_refl U) = LinearMap.id
  /-- Restriction along a composite inclusion is the composite of restrictions. -/
  res_comp : ∀ {U U' U'' : V.Opens} (h : U ≤ U') (h' : U' ≤ U''), res (h.trans h') = res h ∘ₗ res h'

attribute [instance] OModulePresheaf.addCommGroup OModulePresheaf.module
  OModulePresheaf.moduleSections
  OModulePresheaf.isScalarTower

namespace OModulePresheaf

variable {R : Type u} [CommRing R] {V : Scheme.{u}} {π : V ⟶ Spec (.of R)}

section Cochains

variable (F : OModulePresheaf π) (K : V.OrderedAffineCover)

theorem res_refl_apply (U : V.Opens) (x : F.obj U) : F.res (le_refl U) x = x :=
  LinearMap.congr_fun (F.res_refl U) x

theorem res_res {U U' U'' : V.Opens} (h : U ≤ U') (h' : U' ≤ U'') (x : F.obj U'') :
    F.res h (F.res h' x) = F.res (h.trans h') x :=
  LinearMap.congr_fun (F.res_comp h h').symm x

/-- Cech cochains in degree `i`, indexed by increasing tuples of `i + 1` cover indices. -/
abbrev cochain (i : ℕ) : Type u := ∀ s : K.Idx i, F.obj (K.inter s)

/-- The cochain module is zero in degrees at least the number of cover members. -/
theorem subsingleton_cochain_of_card_le {i : ℕ} (hi : Fintype.card K.ι ≤ i) :
    Subsingleton (F.cochain K i) := by
  have := K.isEmpty_idx_of_card_le hi
  infer_instance

/-- Forget the structure sheaf action on each module of sections. -/
def cechBasePresheaf : V.Opensᵒᵖ ⥤ ModuleCat.{u} R where
  obj U := ModuleCat.of R (F.obj U.unop)
  map f := ModuleCat.ofHom (F.res (leOfHom f.unop))
  map_id U := ModuleCat.hom_ext (F.res_refl U.unop)
  map_comp f g := ModuleCat.hom_ext (F.res_comp (leOfHom g.unop) (leOfHom f.unop))

/-- The underlying additive presheaf used by the Stacks ordered complex. -/
abbrev cechAb : TopCat.Presheaf AddCommGrpCat.{u} (TopCat.of V) :=
  F.cechBasePresheaf ⋙ forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u}

section Ordered

variable {I : Type u} [LinearOrder I] (U : I → V.Opens)

/-- Keep the scalar action visible on increasing tuples of an arbitrary family. -/
abbrev orderedC (p : ℕ) :=
  ∀ s : CechCochains.OrdIndex (I := I) p, F.obj (CechCochains.inter (X := TopCat.of V) U s.val)

/-- Upgrade the Stacks differential to a linear map, without a cover hypothesis. -/
def orderedD (p : ℕ) : F.orderedC U p →ₗ[R] F.orderedC U (p + 1) where
  toFun := CechCochains.ordD U F.cechAb p
  map_add' := map_add (CechCochains.ordD U F.cechAb p)
  map_smul' a x := by
    funext s
    let term (y : F.orderedC U p) (j : Fin (p + 2)) :=
      ((-1 : ℤ) ^ j.val) • F.res (CechCochains.inter_le_omit (X := TopCat.of V) U s.val j)
        (y ⟨s.val ∘ j.succAbove, CechCochains.strictMono_omit s.property j⟩)
    change (∑ j, term (a • x) j) = a • ∑ j, term x j
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold term
    rw [Pi.smul_apply, map_smul, smul_comm]

end Ordered

/-- The differential for the family of charts of the cover. -/
def d (i : ℕ) : F.cochain K i →ₗ[R] F.cochain K (i + 1) := F.orderedD K.U i

theorem d_apply (i : ℕ) (c : F.cochain K i) (s : K.Idx (i + 1)) :
    F.d K i c s = ∑ j : Fin (i + 2),
      ((-1 : ℤ) ^ (j : ℕ)) • F.res (CechCochains.inter_le_omit K.U s.val j) (c (K.face s j)) := rfl

/-- The composite of two consecutive differentials of ordered Čech cochains is zero. -/
theorem d_comp_d (i : ℕ) : F.d K (i + 1) ∘ₗ F.d K i = 0 :=
  LinearMap.ext fun c => CechCochains.ordD_ordD K.U F.cechAb i c

/-- Cech cocycles in degree zero, the kernel of the first differential. -/
abbrev H0 : Submodule R (F.cochain K 0) := LinearMap.ker (F.d K 0)

/-- Degree-`i + 1` cocycles modulo the preceding differential image inside the cocycle module. -/
abbrev HSucc (i : ℕ) : Type u :=
  LinearCech.Next (F.d K) i

/-- The positive cohomology in a degree without any cochains is zero. -/
theorem subsingleton_HSucc_of_card_le {i : ℕ} (hi : Fintype.card K.ι ≤ i + 1) :
    Subsingleton (F.HSucc K i) := by
  have := F.subsingleton_cochain_of_card_le K hi
  infer_instance

/-- Finiteness over `R` of `H0` and every positive degree Cech cohomology module. -/
def CechFinite : Prop := Module.Finite R (F.H0 K) ∧ ∀ i, Module.Finite R (F.HSucc K i)

/-- A Čech complex of zero modules has finite cohomology in all degrees. -/
theorem cechFinite_of_subsingleton_cochain (h : ∀ i, Subsingleton (F.cochain K i)) :
    F.CechFinite K := by
  refine ⟨?_, fun i => ?_⟩
  · have := h 0
    have : Subsingleton (F.H0 K) := inferInstance
    infer_instance
  · have := h (i + 1)
    have : Subsingleton (F.HSucc K i) := inferInstance
    infer_instance

end Cochains

section CochainEquiv

variable {V' : Scheme.{u}} {π' : V' ⟶ Spec (.of R)}
variable (F : OModulePresheaf π) (G : OModulePresheaf π')
variable (K : V.OrderedAffineCover) (K' : V'.OrderedAffineCover)
variable (e : ∀ q, F.cochain K q ≃ₗ[R] G.cochain K' q)
variable (he : ∀ q x, e (q + 1) (F.d K q x) = G.d K' q (e q x))

include he in
/-- Finiteness of Čech cohomology is invariant under an equivalence of cochains. -/
theorem cechFinite_iff_of_cochain_equiv : F.CechFinite K ↔ G.CechFinite K' := by
  have transport {A B : Type u} [AddCommGroup A] [Module R A]
      [AddCommGroup B] [Module R B] (f : A ≃ₗ[R] B) :
      Module.Finite R A ↔ Module.Finite R B :=
    ⟨fun h => by have := h; exact Module.Finite.equiv f,
      fun h => by have := h; exact Module.Finite.equiv f.symm⟩
  exact and_congr (transport (LinearEquiv.cochainKernelEquiv (F.d K) (G.d K') e he 0))
    (forall_congr' fun i => transport (LinearEquiv.cochainQuotientEquiv (F.d K) (G.d K') e he i))

end CochainEquiv

variable (F : OModulePresheaf π)

/-- Every affine open has a section module finite over its ring of functions. -/
def IsCoherent : Prop := ∀ U : V.affineOpens, Module.Finite Γ(V, U.val) (F.obj U.val)

/-- On each affine basic open, powers of its defining section clear denominators and kill the
kernel of restriction. -/
def IsQuasicoherent : Prop :=
  ∀ (U : V.affineOpens) (f : Γ(V, U.val)),
    (∀ x : F.obj (V.basicOpen f), ∃ (n : ℕ) (y : F.obj U.val),
        F.res (V.basicOpen_le f) y =
          (V.presheaf.map (homOfLE (V.basicOpen_le f)).op).hom (f ^ n) • x)
      ∧ (∀ y : F.obj U.val, F.res (V.basicOpen_le f) y = 0 → ∃ n : ℕ, (f ^ n : Γ(V, U.val)) • y = 0)

/-- Sections over affine opens disjoint from `Y` form a subsingleton. -/
def SupportedIn (Y : Closeds V) : Prop :=
  ∀ U : V.affineOpens, ((U : V.Opens) : Set V) ∩ Y = ∅ → Subsingleton (F.obj U)

variable (π) in
/-- The structure sheaf presheaf, with its action of `R` induced by `π`. -/
def unit : OModulePresheaf π where
  obj U := Γ(V, U)
  addCommGroup _ := inferInstance
  module U := (Scheme.TwoAffineOpenCover.algebraOfHom π U).toModule
  moduleSections _ := Semiring.toModule
  isScalarTower U := by
    let := Scheme.TwoAffineOpenCover.algebraOfHom π U
    exact IsScalarTower.right
  res {U U'} h :=
    letI := Scheme.TwoAffineOpenCover.algebraOfHom π U
    letI := Scheme.TwoAffineOpenCover.algebraOfHom π U'
    (Scheme.TwoAffineOpenCover.restrictAlgHom π h).toLinearMap
  res_smul h a x := map_mul (V.presheaf.map (homOfLE h).op).hom a x
  res_refl U := by
    let := Scheme.TwoAffineOpenCover.algebraOfHom π U
    exact LinearMap.ext fun x =>
      Stacks.AlgebraicGeometry.QcqsLocalizedRestriction.resRing_self (X := V) (A := U) x
  res_comp {U _V W} h h' := by
    let := Scheme.TwoAffineOpenCover.algebraOfHom π U
    let := Scheme.TwoAffineOpenCover.algebraOfHom π W
    exact LinearMap.ext fun x => (res_trans h' h x).symm

theorem unit_res_apply {U U' : V.Opens} (h : U ≤ U') (x : Γ(V, U')) :
    (unit π).res h (show (unit π).obj U' from x) = (V.presheaf.map (homOfLE h).op).hom x :=
  rfl

section TwoChart

variable (𝒱 : V.TwoAffineOpenCover)

/-- Evaluate the two restrictions even when the common open is smaller than the overlap. -/
def sectionsOnSpan {A B W : V.Opens} (i : W ≤ A) (j : W ≤ B) :
    TwoChartCech.Sections (Scheme.TwoAffineOpenCover.restrictions π i j) :=
  let C := Scheme.TwoAffineOpenCover.restrictions π i j
  letI : Module C.A0 (F.obj A) := F.moduleSections A
  letI : Module C.A1 (F.obj B) := F.moduleSections B
  letI : Module C.A01 (F.obj W) := F.moduleSections W
  haveI : IsScalarTower R C.A0 (F.obj A) := F.isScalarTower A
  haveI : IsScalarTower R C.A1 (F.obj B) := F.isScalarTower B
  haveI : IsScalarTower R C.A01 (F.obj W) := F.isScalarTower W
  { M0 := F.obj A, M1 := F.obj B, M01 := F.obj W
    r0 := F.res i, r1 := F.res j
    r0_smul := F.res_smul i, r1_smul := F.res_smul j }

/-- The full overlap gives the two-chart complex. -/
def twoChartSections : TwoChartCech.Sections (𝒱.cover π) :=
  F.sectionsOnSpan (inf_le_left : 𝒱.U0 ⊓ 𝒱.U1 ≤ 𝒱.U0) inf_le_right

end TwoChart

end OModulePresheaf

end AlgebraicGeometry

end

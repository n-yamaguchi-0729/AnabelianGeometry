/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.Cohomology.Sheaves.OModulePresheafCoherence

public import Nyll.SchemeTheory.Cohomology.Sheaves.OModulePresheafIdealFiltration

public import Mathlib.LinearAlgebra.Quotient.Defs

public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.RingTheory.Localization.Away.Basic
public import Nyll.SchemeTheory.Cohomology.Sheaves.OModulePresheafConstructions
public import Nyll.SchemeTheory.Divisors.IsIntegralSubschemeVanishingIdeal
import StacksFrontier.Topology.Noetherian.IrreduciblePieceGenericPoint

import Mathlib.Tactic.Abel
import Nyll.SchemeTheory.Cohomology.Sheaves.ModulePresheafQuasicoherentIdealPow
import StacksFrontier.AlgebraicGeometry.Schemes.ZariskiAndSeparation.Separated
public import StacksFrontier.AlgebraicGeometry.CartierComplementDense.Basic

/-!
# Dévissage by a complementary ideal

Split the support into an integral component and a proper closed remainder.
Multiplying the presheaf by the ideal of the remainder gives a subobject
annihilated by the ideal of the component. Its cokernel is supported on
the remainder. Descent of the subobject uses affine charts only.
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Opposite

open Stacks.AlgebraicGeometry.CartierComplementDense (res_trans)

namespace AlgebraicGeometry.OModulePresheaf

universe u

namespace ComponentDescent

variable {R : Type u} [CommRing R] {V : Scheme.{u}} {π : V ⟶ Spec (.of R)}
  {Z : Closeds V} {F : OModulePresheaf π}

open Scheme.IdealSheafData (vanishingIdeal)

private abbrev carrier (Z : Closeds V) := (vanishingIdeal Z).subscheme
private abbrev inc (Z : Closeds V) := (vanishingIdeal Z).subschemeι

/-- An affine restriction preserving the trace on the closed subscheme
can be refined by a principal localization acting trivially on sections. -/
private theorem cutoff (Z : Closeds V) (U : V.affineOpens) (W : V.Opens)
    (trace : (inc Z) ⁻¹ᵁ U.val ≤ (inc Z) ⁻¹ᵁ W) :
    ∃ f : Γ(V, U.val), V.basicOpen f ≤ W ∧ f - 1 ∈ (vanishingIdeal Z).ideal U := by
  let C : Closeds V := ⟨(W : Set V)ᶜ, W.is_open'.isClosed_compl⟩
  let J := vanishingIdeal C
  have full : J.ideal U ⊔ (vanishingIdeal Z).ideal U = ⊤ := by
    dsimp only [J]
    erw [← PrimeSpectrum.zeroLocus_empty_iff_eq_top, PrimeSpectrum.zeroLocus_sup,
      Scheme.IdealSheafData.vanishingIdeal_ideal, Scheme.IdealSheafData.vanishingIdeal_ideal,
      PrimeSpectrum.zeroLocus_vanishingIdeal_eq_closure,
      PrimeSpectrum.zeroLocus_vanishingIdeal_eq_closure,
      (C.isClosed'.preimage U.property.fromSpec.continuous).closure_eq,
      (Z.isClosed'.preimage U.property.fromSpec.continuous).closure_eq]
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro p ⟨no, yes⟩
    have mem : U.property.fromSpec p ∈ U.val :=
      (Set.ext_iff.mp U.property.range_fromSpec _).mp (Set.mem_range_self p)
    have r : Set.range (inc Z) = (Z : Set V) :=
      (vanishingIdeal Z).range_subschemeι.trans (Scheme.IdealSheafData.coe_support_vanishingIdeal Z)
    obtain ⟨x, hx⟩ := (Set.ext_iff.mp r _).mpr (Set.mem_preimage.mp yes)
    have mx : (inc Z) x ∈ U.val := by rw [hx]; exact mem
    have wx : (inc Z) x ∈ W := trace (show x ∈ (inc Z) ⁻¹ᵁ U.val from mx)
    rw [hx] at wx
    exact no wx
  obtain ⟨f, hf, g, hg, e⟩ := Submodule.mem_sup.mp
    (show (1 : Γ(V, U.val)) ∈ J.ideal U ⊔ (vanishingIdeal Z).ideal U from full.ge Submodule.mem_top)
  refine ⟨f, ?_, by rw [show f - 1 =
    -g by rw [← e]; abel]; exact ((vanishingIdeal Z).ideal U).neg_mem hg⟩
  intro x hx
  obtain ⟨p, rfl⟩ : x ∈ Set.range U.property.fromSpec :=
    U.property.range_fromSpec.symm ▸ V.basicOpen_le f hx
  have hp : p ∈ U.property.fromSpec ⁻¹ᵁ V.basicOpen f := hx
  rw [U.property.fromSpec_preimage_basicOpen] at hp
  by_contra outside
  dsimp only [J] at hf
  rw [Scheme.IdealSheafData.vanishingIdeal_ideal] at hf
  exact (PrimeSpectrum.mem_basicOpen f p).mp hp
    ((PrimeSpectrum.mem_vanishingIdeal _ _).mp hf p (Set.mem_preimage.mpr outside))

/-- A quasicoherent presheaf supported scheme-theoretically on the component. -/
structure Data (Z : Closeds V) (F : OModulePresheaf π) : Prop where
  /-- Quasicoherence on the ambient scheme. -/
  q : F.IsQuasicoherent
  /-- The defining ideal acts by zero. -/
  killed : IdealAnnihilates π (vanishingIdeal Z) F

variable (d : Data Z F)

include d in
private theorem principal (U : V.affineOpens) (f : Γ(V,
  U.val)) (hf : f - 1 ∈ (vanishingIdeal Z).ideal U)
    {W : V.Opens} (h : W ≤ U.val) (eq : W = V.basicOpen f) :
    Function.Bijective (F.res h) := by
  subst W
  have acts (A : V.affineOpens) (g : Γ(V, A.val)) (hg : g - 1 ∈ (vanishingIdeal Z).ideal A)
      (x : F.obj A.val) (n : ℕ) : (g ^ n : Γ(V, A.val)) • x = x := by
    have fix := d.killed A _ hg x
    rw [sub_smul, one_smul, sub_eq_zero] at fix
    induction n with
    | zero => rw [pow_zero, one_smul]
    | succ n ih => rw [pow_succ, mul_smul, fix, ih]
  constructor
  · intro x y e
    obtain ⟨n, he⟩ := (d.q U f).2 (x - y) (by rw [map_sub, e, sub_self])
    exact sub_eq_zero.mp ((acts U f hf _ n).symm.trans he)
  · intro x
    obtain ⟨n, y, hy⟩ := (d.q U f).1 x
    refine ⟨y, hy.trans ?_⟩
    rw [map_pow]
    refine acts (V.affineBasicOpen f) _ ?_ x n
    erw [← map_one (V.presheaf.map (homOfLE h).op).hom, ← map_sub,
      ← (vanishingIdeal Z).map_ideal_basicOpen U f]
    exact Ideal.mem_map_of_mem _ hf

include d in
private theorem traceIso {U W : V.affineOpens} (h : W.val ≤ U.val)
    (trace : (inc Z) ⁻¹ᵁ U.val ≤ (inc Z) ⁻¹ᵁ W.val) : Function.Bijective (F.res h) := by
  obtain ⟨f, k, hf⟩ := cutoff Z U W.val trace
  let ρ := (V.presheaf.map (homOfLE h).op).hom
  have hf' : ρ f - 1 ∈ (vanishingIdeal Z).ideal W := by
    erw [← map_one ρ, ← map_sub, ← (vanishingIdeal Z).map_ideal h]
    exact Ideal.mem_map_of_mem _ hf
  have e := principal d W (ρ f) hf' k ((Scheme.basicOpen_res _ _ _).trans (inf_eq_right.mpr k)).symm
  apply (e.of_comp_iff' _).mp
  rw [← LinearMap.coe_comp, ← F.res_comp]
  exact principal d U f hf _ rfl

/-- Factor a scalar action through a surjective ring map. -/
private theorem descendAction {A B M : Type u} [CommRing A] [CommRing B] [AddCommGroup M]
    [Module A M] (f : A →+* B) (onto : Function.Surjective f)
    (kill : ∀ a, f a = 0 → ∀ x : M, a • x = 0) :
    ∃ m : Module B M, let := m; ∀ a (x : M), f a • x = a • x := by
  let : SMul B M := ⟨fun b x => (onto b).choose • x⟩
  have compatible (a : A) (x : M) : f a • x = a • x := by
    have eq := kill ((onto (f a)).choose - a)
      (by rw [map_sub, (onto _).choose_spec, sub_self]) x
    exact sub_eq_zero.mp ((sub_smul _ _ _).symm.trans eq)
  exact ⟨Function.Surjective.moduleLeft f onto compatible, compatible⟩

include d in
private theorem liftAction (U : V.affineOpens) :
    ∃ m : Module Γ(carrier Z, (inc Z) ⁻¹ᵁ U.val) (F.obj U.val),
      let := m; ∀ a (x : F.obj U.val), ((inc Z).app U.val).hom a • x = a • x :=
  descendAction _ ((vanishingIdeal Z).subschemeι_app_surjective U) fun a ha =>
    d.killed U a (by rw [← (vanishingIdeal Z).ker_subschemeι_app U]; exact ha)

private abbrev Index (Z : Closeds V) (W : (carrier Z).Opens) :=
  {U : V.affineOpens // (inc Z) ⁻¹ᵁ U.val ≤ W}

private abbrev action (d : Data Z F) (W : (carrier Z).Opens) (U : Index Z W) :
    Module Γ(carrier Z, W) (F.obj U.val.val) :=
  let := (liftAction d U.val).choose
  Module.compHom _ ((carrier Z).presheaf.map (homOfLE U.property).op).hom

include d in
private theorem act {W : (carrier Z).Opens} (U : Index Z W)
    (c : Γ(carrier Z, W)) (a : Γ(V, U.val.val))
    (e : ((inc Z).app U.val.val).hom a = ((carrier Z).presheaf.map (homOfLE U.property).op).hom c)
    (x : F.obj U.val.val) : let := action d W U; c • x = a • x := by
  let := (liftAction d U.val).choose
  change ((carrier Z).presheaf.map (homOfLE U.property).op).hom c • x = a • x
  rw [← e]
  exact (liftAction d U.val).choose_spec a x

private def cone (Z : Closeds V) (F : OModulePresheaf π) (W : (carrier Z).Opens) :
    Submodule R (∀ U : Index Z W, F.obj U.val.val) :=
  ⨅ (A : Index Z W) (B : Index Z W) (h : A.val.val ≤ B.val.val),
    LinearMap.ker ((F.res h).comp (LinearMap.proj
      (φ := fun T : Index Z W => F.obj T.val.val) B) - LinearMap.proj A)

private theorem compatible {W : (carrier Z).Opens} (x : ∀ U : Index Z W, F.obj U.val.val) :
    x ∈ cone Z F W ↔ ∀ (A B : Index Z W) (h : A.val.val ≤ B.val.val), F.res h (x B) = x A := by
  simp only [cone, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.sub_apply,
    LinearMap.comp_apply, LinearMap.proj_apply, sub_eq_zero]

private abbrev coneAction (d : Data Z F) (W : (carrier Z).Opens) :
    Module Γ(carrier Z, W) (cone Z F W) := by
  let := action d W
  let : SMul Γ(carrier Z, W) (cone Z F W) := ⟨fun c x => ⟨c • x.val, by
    refine (compatible _).mpr fun A B h => ?_
    obtain ⟨a, ha⟩ := (vanishingIdeal Z).subschemeι_app_surjective B.val
      (((carrier Z).presheaf.map (homOfLE B.property).op).hom c)
    have hb : ((inc Z).app A.val.val).hom ((V.presheaf.map (homOfLE h).op).hom a) =
        ((carrier Z).presheaf.map (homOfLE A.property).op).hom c := by
      rw [← CommRingCat.comp_apply, (inc Z).naturality, CommRingCat.comp_apply, ha,
        ← CommRingCat.comp_apply, ← Functor.map_comp]
      rfl
    change F.res h (c • x.val B) = c • x.val A
    rw [act d B c a ha, F.res_smul, (compatible _).mp x.property A B h, act d A c _ hb]⟩⟩
  exact Function.Injective.module Γ(carrier Z, W) ⟨⟨Subtype.val, rfl⟩, fun _ _ => rfl⟩
    Subtype.val_injective (fun _ _ => rfl)

private def descend (d : Data Z F) : OModulePresheaf ((inc Z) ≫ π) where
  obj W := cone Z F W
  addCommGroup _ := inferInstance
  module _ := inferInstance
  moduleSections := coneAction d
  isScalarTower W := by
    let := Scheme.TwoAffineOpenCover.algebraOfHom ((inc Z) ≫ π) W
    let := coneAction d W
    refine IsScalarTower.of_algebraMap_smul fun r x => Subtype.ext (funext fun U => ?_)
    let := Scheme.TwoAffineOpenCover.algebraOfHom π U.val.val
    let := Scheme.TwoAffineOpenCover.algebraOfHom ((inc Z) ≫ π) ((inc Z) ⁻¹ᵁ U.val.val)
    have := F.isScalarTower U.val.val
    refine (act d U (algebraMap R Γ(carrier Z, W) r) (algebraMap R Γ(V,
      U.val.val) r) ?_ (x.val U)).trans (algebraMap_smul _ _ _)
    rw [Scheme.Hom.app_eq_appLE, appLE_algebraMap]
    exact ((Scheme.TwoAffineOpenCover.restrictAlgHom ((inc Z) ≫ π) U.property).commutes r).symm
  res {W W'} h :=
    { toFun := fun x => ⟨fun A => x.val ⟨A.val, A.property.trans h⟩, (compatible _).mpr
        fun A B k => (compatible _).mp x.property ⟨A.val, A.property.trans h⟩ ⟨B.val,
          B.property.trans h⟩ k⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  res_smul {W W'} h c x := by
    refine Subtype.ext (funext fun U => ?_)
    let B : Index Z W' := ⟨U.val, U.property.trans h⟩
    let := (liftAction d U.val).choose
    change ((carrier Z).presheaf.map (homOfLE B.property).op).hom c • x.val B =
      ((carrier Z).presheaf.map (homOfLE U.property).op).hom
        (((carrier Z).presheaf.map (homOfLE h).op).hom c) • x.val B
    rw [res_trans]
  res_refl _ := LinearMap.ext fun _ => rfl
  res_comp _ _ := LinearMap.ext fun _ => rfl

private def evaluate (d : Data Z F) : AffHom (pushforward π (inc Z) (descend d)) F where
  app U := (LinearMap.proj (⟨U, le_rfl⟩ : Index Z ((inc Z) ⁻¹ᵁ U.val))).comp (cone Z F _).subtype
  app_smul U a x := by
    let A : Index Z ((inc Z) ⁻¹ᵁ U.val) := ⟨U, le_rfl⟩
    refine act d A (((inc Z).appLE U.val _ le_rfl).hom a) a ?_ (x.val A)
    change ((inc Z).app U.val).hom a = ((carrier Z).presheaf.map (𝟙 _)).hom _
    rw [(carrier Z).presheaf.map_id, Scheme.Hom.appLE_eq_app]
    rfl
  naturality {A B} h := LinearMap.ext fun x =>
    ((compatible _).mp x.property ⟨A, (Opens.map (inc Z).base).monotone h⟩ ⟨B, le_rfl⟩ h).symm

include d in
private theorem chart [IsSeparated π] (U : V.affineOpens) :
    Function.Bijective ((evaluate d).app U) := by
  let W := (inc Z) ⁻¹ᵁ U.val
  let base : Index Z W := ⟨U, le_rfl⟩
  let meet (A : Index Z W) : Index Z W :=
    ⟨⟨A.val.val ⊓ U.val,
      AlgebraicGeometry.isAffineOpen_inf_of_isSeparated π A.val.property U.property⟩,
      (Opens.map (inc Z).base).monotone inf_le_right⟩
  have bij (A : Index Z W) :
      Function.Bijective (F.res (show (meet A).val.val ≤ A.val.val from inf_le_left)) :=
    traceIso d (U := A.val) (W := (meet A).val) inf_le_left fun _ h => ⟨h, A.property h⟩
  have eq (x : cone Z F W) (A : Index Z W) :
      F.res (show (meet A).val.val ≤ A.val.val from inf_le_left) (x.val A) =
      F.res (show (meet A).val.val ≤ U.val from inf_le_right) (x.val base) :=
    ((compatible _).mp x.property (meet A) A inf_le_left).trans
      ((compatible _).mp x.property (meet A) base inf_le_right).symm
  constructor
  · intro x y e
    refine Subtype.ext (funext fun A => (bij A).1 ?_)
    exact (eq x A).trans ((congrArg (F.res _) e).trans (eq y A).symm)
  · intro y
    choose x hx using fun A => (bij A).2 (F.res (show (meet A).val.val ≤ U.val from inf_le_right) y)
    refine ⟨⟨x, (compatible _).mpr fun A B h => (bij A).1 ?_⟩, (bij base).1 (hx base)⟩
    have k : (meet A).val.val ≤ (meet B).val.val := inf_le_inf_right U.val h
    exact (F.res_res _ _ _).trans ((F.res_res k inf_le_left (x B)).symm.trans
      ((congrArg (F.res k) (hx B)).trans ((F.res_res _ _ _).trans (hx A).symm)))

include d in
private theorem coherent [IsSeparated π] [IsLocallyNoetherian V] (c : F.IsCoherent) :
    (pushforward π (inc Z) (descend d)).IsCoherent := by
  intro U
  have := c U
  have := IsLocallyNoetherian.component_noetherian U
  exact Module.Finite.of_injective ((evaluate d).appSections U) (chart d U).1

include d in
private theorem quasi [IsSeparated π] : (pushforward π (inc Z) (descend d)).IsQuasicoherent := by
  intro U f
  let A := V.affineBasicOpen f
  let τ := evaluate d
  have nat := τ.naturality_apply (U := A) (U' := U) (V.basicOpen_le f)
  constructor
  · intro x
    obtain ⟨n, y, e⟩ := (d.q U f).1 (τ.app A x)
    obtain ⟨w, hw⟩ := (chart d U).2 y
    refine ⟨n, w, (chart d A).1 ?_⟩
    change τ.app A _ = τ.app A _
    erw [nat, τ.app_smul]
    exact (congrArg (F.res _) hw).trans e
  · intro y e
    obtain ⟨n, hn⟩ := (d.q U f).2 (τ.app U y) ((nat y).symm.trans
      ((congrArg (τ.app A) e).trans (map_zero _)))
    refine ⟨n, (chart d U).1 ?_⟩
    rw [(evaluate d).app_smul, map_zero]
    exact hn

private theorem outside (Z : Closeds V) (U : V.affineOpens)
    (e : (U.val : Set V) ∩ Z = ∅) : (vanishingIdeal Z).ideal U = ⊤ := by
  rw [Scheme.IdealSheafData.vanishingIdeal_ideal]
  have empty : U.property.fromSpec ⁻¹' (Z : Set V) = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun p hp =>
      Set.eq_empty_iff_forall_notMem.mp e _ ⟨(Set.ext_iff.mp U.property.range_fromSpec _).mp
        (Set.mem_range_self p), hp⟩
  erw [empty]
  exact top_unique fun a _ => (PrimeSpectrum.mem_vanishingIdeal _ _).mpr fun _ h => False.elim h

include d in
private theorem support [IsSeparated π] : (pushforward π (inc Z) (descend d)).SupportedIn Z := by
  intro U e
  have vanish : Subsingleton (F.obj U.val) := subsingleton_of_forall_eq 0 fun x =>
    (one_smul Γ(V, U.val) x).symm.trans (d.killed U _ ((outside Z U e).ge Submodule.mem_top) x)
  exact (chart d U).1.subsingleton

private def replace [IsSeparated π] (d : Data Z F) {G H : OModulePresheaf π}
    (s : SES F G H) : AffSES (pushforward π (inc Z) (descend d)) G H where
  inc := s.inc.toAffHom.comp (evaluate d)
  proj := s.proj.toAffHom
  injective U := (s.injective U.val).comp (chart d U).1
  surjective U := s.surjective U.val
  exact U := by
    change LinearMap.range ((s.inc.app U.val).comp ((evaluate d).app U)) = _
    rw [LinearMap.range_comp, LinearMap.range_eq_top.mpr (chart d U).2, Submodule.map_top]
    exact s.exact U.val

end ComponentDescent

open ComponentDescent

theorem hasDevissageStep : HasDevissageStep.{u} := by
  intro R _ _ V π _ _ F c q Y nonempty _ annihilates
  obtain ⟨O, opn, _, _, p, hp, contained⟩ :=
    Topology.exists_isOpen_isIrreducible_genericPoint (W := Set.univ) isOpen_univ
      (Y : Set V) Y.isClosed' (by rwa [Set.univ_inter])
  let Z : Closeds V := ⟨closure {p}, isClosed_closure⟩
  let T : Closeds V := ⟨(Y : Set V) \ O, Y.isClosed'.sdiff opn⟩
  have irr : IsIrreducible (Z : Set V) := isIrreducible_singleton.closure
  have small : T < Y := ⟨Set.sdiff_subset, fun h => (h hp.2).2 hp.1.1⟩
  let J := Scheme.IdealSheafData.vanishingIdeal T
  let K := idealPow π J F 1
  let a := idealPowInclusion π J F 1
  have qc : K.IsQuasicoherent := isQuasicoherent_idealPow π J F 1 q
  have d : Data Z K := by
    refine ⟨qc, ?_⟩
    intro U b hb x
    let L := LinearMap.lsmul Γ(V, U.val) (F.obj U.val) b
    have le : J.ideal U ^ 1 • (⊤ : Submodule Γ(V, U.val) (F.obj U.val)) ≤ LinearMap.ker L := by
      rw [pow_one]
      refine Submodule.smul_le.mpr fun t ht y _ => ?_
      change b • t • y = 0
      rw [← mul_smul]
      apply annihilates U _ _ y
      dsimp only [J] at ht
      rw [Scheme.IdealSheafData.vanishingIdeal_ideal] at hb ht ⊢
      refine (PrimeSpectrum.mem_vanishingIdeal _ _).mpr fun P hP => ?_
      have mem : U.property.fromSpec P ∈ Y := hP
      by_cases inside : U.property.fromSpec P ∈ O
      · exact P.asIdeal.mul_mem_right _ ((PrimeSpectrum.mem_vanishingIdeal _ _).mp hb P
          (Set.mem_preimage.mpr (contained ⟨⟨inside, trivial⟩, mem⟩)))
      · exact P.asIdeal.mul_mem_left _ ((PrimeSpectrum.mem_vanishingIdeal _ _).mp ht P
          (Set.mem_preimage.mpr ⟨mem, inside⟩))
    exact Subtype.ext (le ((mem_idealPowSub_iff_of_affine π J F 1 U x.val).mp x.property))
  refine ⟨{
    Z₀ := Z
    isIntegral := Scheme.isIntegral_subscheme_vanishingIdeal Z irr
    Z₀_le := closure_minimal (Set.singleton_subset_iff.mpr hp.2) Y.isClosed'
    Z₀_nonempty := irr.nonempty
    H := descend d
    isCoherent_pushforward := coherent d (isCoherent_idealPow π J F 1 c)
    isQuasicoherent_pushforward := quasi d
    supportedIn_pushforward := support d
    G₃ := coker a
    ses := ComponentDescent.replace d (cokernelSequence a fun _ => Subtype.val_injective)
    Z₁ := T
    Z₁_lt := small
    isCoherent_G₃ := isCoherent_coker a c
    isQuasicoherent_G₃ := isQuasicoherent_coker a q qc
    supportedIn_G₃ := ?_ }⟩
  intro U disjoint
  change Subsingleton (F.obj U.val ⧸ LinearMap.range (a.app U.val))
  apply Submodule.Quotient.subsingleton_iff.mpr
  apply LinearMap.range_eq_top.mpr
  intro y
  refine ⟨⟨y, (mem_idealPowSub_iff_of_affine π J F 1 U y).mpr ?_⟩, rfl⟩
  rw [pow_one, show J.ideal U = ⊤ from outside T U disjoint]
  rw [← one_smul Γ(V, U.val) y]
  exact Submodule.smul_mem_smul (show (1 : Γ(V, U.val)) ∈ (⊤ : Ideal Γ(V,
    U.val)) from Submodule.mem_top)
      (show y ∈ (⊤ : Submodule Γ(V, U.val) (F.obj U.val)) from Submodule.mem_top)

end AlgebraicGeometry.OModulePresheaf

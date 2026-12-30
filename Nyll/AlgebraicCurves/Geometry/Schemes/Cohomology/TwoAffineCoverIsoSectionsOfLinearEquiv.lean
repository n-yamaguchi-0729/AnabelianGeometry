/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.OpenImmersion
public import Nyll.SchemeTheory.Cohomology.Cech.TwoAffineOpenCover
public import Nyll.AlgebraicCurves.Cohomology.Cech.TwoChart.SectionsOf
public import Nyll.AlgebraicCurves.Geometry.Picard.Functor.Functor
public import Nyll.SchemeTheory.Modules.Quasicoherent.TildeLocalization
public import Nyll.SchemeTheory.Modules.HomRestrictEqOpenImmersion
public import Nyll.SchemeTheory.Modules.LocalMorphisms
public import Nyll.AlgebraicCurves.Geometry.Schemes.Cohomology.TwoAffineCoverSectionsOfOverlapLinearEquivBaseChange
public import Mathlib.Util.WithWeakNamespace
import StacksFrontier.AlgebraicGeometry.Modules.QuasicoherentBaseChange
import StacksFrontier.Topology.Sheaves.Basis.ModuleHomOnBasis

/-! # Two affine charts determine a quasi-coherent module

Use the basis of affine opens contained in one of the two charts. On
every such open the Stacks restriction equivalence transports a chart
isomorphism by extension of scalars. Uniqueness of this transport makes
the two prescriptions agree and gives naturality on the whole basis.
-/

@[expose] public noncomputable section

open CategoryTheory TensorProduct TopologicalSpace
open scoped TensorProduct
open Stacks.AlgebraicGeometry.QuasicoherentBaseChange

universe u

namespace AlgebraicGeometry.Scheme.TwoAffineOpenCover

namespace AffineDescent

variable {X : Scheme.{u}} {M N : X.Modules} {U V W : X.Opens}

/-- Linear identification of sections on an open set. -/
abbrev Comparison (M N : X.Modules) (U : X.Opens) :=
  Γ(M, U) ≃ₗ[Γ(X, U)] Γ(N, U)

/-- Compatibility of identifications with restriction. -/
def Compatible (h : V ≤ U) (a : Comparison M N U) (b : Comparison M N V) : Prop :=
  ∀ s, b (M.presheaf.map (homOfLE h).op s) = N.presheaf.map (homOfLE h).op (a s)

theorem Compatible.trans {a : Comparison M N U} {b : Comparison M N V}
    {d : Comparison M N W} {h : V ≤ U} {k : W ≤ V}
    (ab : Compatible h a b) (bd : Compatible k b d) : Compatible (k.trans h) a d := by
  intro s
  change d (M.presheaf.map ((homOfLE h).op ≫ (homOfLE k).op) s) =
    N.presheaf.map ((homOfLE h).op ≫ (homOfLE k).op) (a s)
  rw [Functor.map_comp, Functor.map_comp]
  exact (bd _).trans (congrArg (N.presheaf.map (homOfLE k).op) (ab s))

variable [M.IsQuasicoherent] [N.IsQuasicoherent]

theorem restrict (hu : IsAffineOpen U) (hv : IsAffineOpen V) (h : V ≤ U)
    (a : Comparison M N U) : ∃ b : Comparison M N V, Compatible h a b := by
  let := algebraOfLE X h
  let A := baseChangeEquiv M hv hu h
  let B := baseChangeEquiv N hv hu h
  let D := LinearEquiv.baseChange Γ(X, U) Γ(X, V) _ _ a
  refine ⟨A.symm.trans (D.trans B), fun s => ?_⟩
  have lift : A.symm (M.presheaf.map (homOfLE h).op s) = 1 ⊗ₜ[Γ(X, U)] s :=
    A.symm_apply_eq.mpr (baseChangeEquiv_one_tmul M hv hu h s).symm
  rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, lift]
  change B (LinearEquiv.baseChange _ _ _ _ a (1 ⊗ₜ[Γ(X, U)] s)) = _
  rw [LinearEquiv.baseChange_tmul]
  exact baseChangeEquiv_one_tmul N hv hu h (a s)

omit [N.IsQuasicoherent] in
theorem unique (hu : IsAffineOpen U) (hv : IsAffineOpen V) {h : V ≤ U}
    {a : Comparison M N U} {b d : Comparison M N V}
    (ab : Compatible h a b) (ad : Compatible h a d) : b = d := by
  let := algebraOfLE X h
  let A := baseChangeEquiv M hv hu h
  apply LinearEquiv.ext
  intro x
  obtain ⟨z, rfl⟩ := A.surjective x
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul r m =>
    have unit : b (A (1 ⊗ₜ[Γ(X, U)] m)) = d (A (1 ⊗ₜ[Γ(X, U)] m)) := by
      rw [show A (1 ⊗ₜ[Γ(X, U)] m) = _ from baseChangeEquiv_one_tmul M hv hu h m]
      exact (ab m).trans (ad m).symm
    have factor : r ⊗ₜ[Γ(X, U)] m = r • (1 ⊗ₜ[Γ(X, U)] m : Γ(X, V) ⊗[Γ(X, U)] Γ(M, U)) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [factor, map_smul, map_smul, map_smul, unit]

theorem below (hu : IsAffineOpen U) (hv : IsAffineOpen V) (hw : IsAffineOpen W)
    {a : Comparison M N U} {b : Comparison M N V} {d : Comparison M N W}
    {j : V ≤ U} {k : W ≤ U} (i : W ≤ V)
    (ab : Compatible j a b) (ad : Compatible k a d) : Compatible i b d := by
  obtain ⟨r, hr⟩ := restrict hv hw i b
  exact (unique hu hw (ab.trans hr) ad) ▸ hr

variable (𝒱 : X.TwoAffineOpenCover)

/-- Local comparison data on a chart. -/
abbrev Chart := {W : X.Opens // IsAffineOpen W ∧ (W ≤ 𝒱.U0 ∨ W ≤ 𝒱.U1)}

theorem basis : Opens.IsBasis (Set.range fun W : Chart 𝒱 => W.val) := by
  rw [Opens.isBasis_iff_nbhd]
  intro O x hx
  have loc : x ∈ 𝒱.U0 ⊔ 𝒱.U1 := by rw [𝒱.sup_eq_top]; trivial
  rcases Opens.mem_sup.mp loc with h | h
  · obtain ⟨V, hv, mem, le⟩ := Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens
      (show x ∈ O ⊓ 𝒱.U0 from ⟨hx, h⟩)
    exact ⟨V, ⟨⟨V, hv, Or.inl (le.trans inf_le_right)⟩, rfl⟩, mem, le.trans inf_le_left⟩
  · obtain ⟨V, hv, mem, le⟩ := Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens
      (show x ∈ O ⊓ 𝒱.U1 from ⟨hx, h⟩)
    exact ⟨V, ⟨⟨V, hv, Or.inr (le.trans inf_le_right)⟩, rfl⟩, mem, le.trans inf_le_left⟩

theorem glue (a : Comparison M N 𝒱.U0) (b : Comparison M N 𝒱.U1)
    (d : Comparison M N (𝒱.U0 ⊓ 𝒱.U1))
    (ad : Compatible inf_le_left a d) (bd : Compatible inf_le_right b d) :
    Nonempty (M ≅ N) := by
  have localChoice (W : Chart 𝒱) : ∃ t : Comparison M N W.val,
      (∀ i : W.val ≤ 𝒱.U0, Compatible i a t) ∧ (∀ j : W.val ≤ 𝒱.U1, Compatible j b t) := by
    by_cases both : W.val ≤ 𝒱.U0 ⊓ 𝒱.U1
    · obtain ⟨t, ht⟩ := restrict 𝒱.isAffineOpen_inf W.property.1 both d
      exact ⟨t, fun _ => ad.trans ht, fun _ => bd.trans ht⟩
    rcases W.property.2 with i | j
    · obtain ⟨t, ht⟩ := restrict 𝒱.isAffineOpen_U0 W.property.1 i a
      exact ⟨t, fun _ => ht, fun j => (both (le_inf i j)).elim⟩
    · obtain ⟨t, ht⟩ := restrict 𝒱.isAffineOpen_U1 W.property.1 j b
      exact ⟨t, fun i => (both (le_inf i j)).elim, fun _ => ht⟩
  choose t ht using localChoice
  refine ⟨Stacks.BasisRestriction.moduleSheafIsoOfSectionIsoOnBasis (𝒪 := X.ringCatSheaf)
    M N (fun W : Chart 𝒱 => W.val) (fun W => (t W).toModuleIso) (basis 𝒱) ?_⟩
  intro V W (i : W.val ≤ V.val) s
  rcases V.property.2 with h | h
  · exact below 𝒱.isAffineOpen_U0 V.property.1 W.property.1 i ((ht V).1 h) ((ht W).1 (i.trans h)) s
  · exact below 𝒱.isAffineOpen_U1 V.property.1 W.property.1 i ((ht V).2 h) ((ht W).2 (i.trans h)) s

end AffineDescent

theorem nonempty_iso_of_sectionsOf_linearEquiv_of_isInvertible
    {R : Type u} [CommRing R] {X : Scheme.{u}} (𝒱 : X.TwoAffineOpenCover) (c : X ⟶ Spec (.of R))
    (L L' : X.Modules) (hL : Scheme.Modules.IsInvertible L) (hL' : Scheme.Modules.IsInvertible L')
    (e0 : (𝒱.sectionsOf c L).M0 ≃ₗ[(𝒱.cover c).A0] (𝒱.sectionsOf c L').M0)
    (e1 : (𝒱.sectionsOf c L).M1 ≃ₗ[(𝒱.cover c).A1] (𝒱.sectionsOf c L').M1)
    (e01 : (𝒱.sectionsOf c L).M01 ≃ₗ[(𝒱.cover c).A01] (𝒱.sectionsOf c L').M01)
    (he0 : ∀ m, e01 ((𝒱.sectionsOf c L).r0 m) = (𝒱.sectionsOf c L').r0 (e0 m))
    (he1 : ∀ m, e01 ((𝒱.sectionsOf c L).r1 m) = (𝒱.sectionsOf c L').r1 (e1 m)) :
    Nonempty (L ≅ L') := by
  have : L.IsQuasicoherent := L.isQuasicoherent_of_locallyTrivial hL.exists_trivialization
  have : L'.IsQuasicoherent := L'.isQuasicoherent_of_locallyTrivial hL'.exists_trivialization
  exact AffineDescent.glue 𝒱 (M := L) (N := L') e0 e1 e01 he0 he1

end AlgebraicGeometry.Scheme.TwoAffineOpenCover

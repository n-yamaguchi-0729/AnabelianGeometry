/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.Cohomology.Sheaves.OModulePresheafLerayDoubleComplex
public import Nyll.SchemeTheory.ProjectiveSpace.Cover
public import Nyll.SchemeTheory.Morphisms.ChowDatum
public import Nyll.SchemeTheory.Morphisms.ChowDatumProj
public import Nyll.SchemeTheory.Cohomology.Cech.ModulePresheafCechFiniteUnitClosedImmersionProj
public import Nyll.SchemeTheory.Cohomology.Sheaves.ModulePresheafLerayHTotEquiv
public import Nyll.SchemeTheory.Cohomology.Sheaves.ModulePresheafLerayE2IEquiv
public import Nyll.SchemeTheory.Cohomology.Sheaves.ModulePresheafLerayCoherentRelHPresheafChow
public import Nyll.SchemeTheory.Cohomology.Sheaves.ModulePresheafLerayQuasicoherentRelHPresheafChow
public import Nyll.SchemeTheory.Cohomology.Sheaves.ModulePresheafLeraySupportedInRelHPresheafChow
public import Nyll.SchemeTheory.Cohomology.Sheaves.ModulePresheafLerayChowSES
public import Nyll.SchemeTheory.HomologicalAlgebra.DoubleComplexBoundedSpectralSequence
public import Nyll.SchemeTheory.Cohomology.Sheaves.ModulePresheafAffSESConnectingHom
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.RingTheory.Noetherian.Basic
public import Nyll.SchemeTheory.Cohomology.Cech.OrderedAffineCoverCech
public import Nyll.SchemeTheory.Cohomology.Sheaves.DoubleComplex

/-! # Finiteness at the edge of the Leray spectral sequence -/

@[expose] public section

universe u

open CategoryTheory TopologicalSpace

namespace AlgebraicGeometry.OModulePresheaf

open Leray

private theorem finiteFamily_iff {R : Type u} [CommRing R] {X : Scheme.{u}}
    {f : X ⟶ Spec (.of R)} (F : OModulePresheaf f) (K : X.OrderedAffineCover)
    (M : ℕ → Type u) [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)]
    (zero : Nonempty (M 0 ≃ₗ[R] F.H0 K))
    (positive : ∀ i, Nonempty (M (i + 1) ≃ₗ[R] F.HSucc K i)) :
    (∀ i, Module.Finite R (M i)) ↔ F.CechFinite K := by
  obtain ⟨e⟩ := zero
  let g (i : ℕ) := Classical.choice (positive i)
  constructor
  · intro h
    have := h 0
    refine ⟨Module.Finite.equiv e, fun i => ?_⟩
    have := h (i + 1)
    exact Module.Finite.equiv (g i)
  · rintro ⟨h, h'⟩ (_ | i)
    · exact Module.Finite.equiv e.symm
    · have := h' i
      exact Module.Finite.equiv (g i).symm

/-- For separated schemes, knowing finiteness on the total space and on
positive relative cohomology suffices for the degree zero direct image. -/
theorem Leray.finite_direct_image {R : Type u} [CommRing R] [IsNoetherianRing R]
    {X Y : Scheme.{u}} (p : X ⟶ Y) (f : Y ⟶ Spec (.of R))
    [IsSeparated f] [IsSeparated (p ≫ f)] (K : Y.OrderedAffineCover) (L : X.OrderedAffineCover)
    (total : (unit (p ≫ f)).CechFinite L)
    (positive : ∀ q, 1 ≤ q → (relHPresheaf p f L q).CechFinite K) :
    (relHPresheaf p f L 0).CechFinite K := by
  let B := LerayDblCpx p f K L
  obtain ⟨left, right⟩ := nonempty_E2I_equiv p f K L
  have row (q : ℕ) := finiteFamily_iff (relHPresheaf p f L q) K
    (fun i => DoubleComplex.E₂I B i q) (left q) (fun i => right i q)
  apply (row 0).mp
  intro i
  by_cases h : i ≤ B.N
  · obtain ⟨e, es⟩ := nonempty_HTot_equiv p f K L
    obtain ⟨conv⟩ := DoubleComplex.boundedSpectralSequence R B
    exact conv.finite_E2_q0
      ((finiteFamily_iff (unit (p ≫ f)) L (DoubleComplex.HTot B) e es).mpr total)
      (fun a b hb => (row b).mpr (positive b hb) a) i h
  · have : Subsingleton (B.C i 0) := B.hBound i 0 (Or.inl (lt_of_not_ge h).le)
    have : Subsingleton (DoubleComplex.E₂I B i 0) := inferInstance
    infer_instance

attribute [local instance] MvPolynomial.gradedAlgebra in
theorem cechFinite_unit_of_isIntegral_of_ih
    {R : Type u} [CommRing R] [IsNoetherianRing R] {Z : Scheme.{u}} (πZ : Z ⟶ Spec (.of R))
      [IsProper πZ]
    [IsIntegral Z] (K : Z.OrderedAffineCover)
    (ih : ∀ F : OModulePresheaf πZ, F.IsCoherent → F.IsQuasicoherent →
      ∀ Y' < (⊤ : TopologicalSpace.Closeds Z), F.SupportedIn Y' → F.CechFinite K) :
    (OModulePresheaf.unit πZ).CechFinite K := by
  obtain ⟨D⟩ := ChowDatumProj.nonempty_of πZ (ChowDatum.nonempty πZ)
  have small : (⟨(D.U : Set Z)ᶜ, D.U.isOpen.isClosed_compl⟩ : Closeds Z) < ⊤ := by
    obtain ⟨x, hx⟩ := D.hU_dense.nonempty
    exact ⟨le_top, fun le => (le (show x ∈ (⊤ : Closeds Z) from trivial)) hx⟩
  obtain ⟨Q, seq, coh, qc, supp⟩ := exists_chowSES πZ D
  refine cechFinite_of_affSES_left seq.toAffSES K ?_ (ih Q coh qc _ small supp)
  have : IsSeparated (D.p ≫ πZ) := inferInstance
  refine Leray.finite_direct_image D.p πZ K (ProjSpace.stdCoverPullback D.ιN) ?_ ?_
  · rw [← D.hoverN]
    exact cechFinite_unit_of_isClosedImmersion_proj D.ιN
  · intro q hq
    exact ih _ (isCoherent_relHPresheaf_chow πZ D q) (isQuasicoherent_relHPresheaf_chow πZ D q)
      _ small (supportedIn_relHPresheaf_chow πZ D q hq)

end AlgebraicGeometry.OModulePresheaf

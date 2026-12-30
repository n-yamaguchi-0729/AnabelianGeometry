/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Geometry.Picard.Functor.Functor
public import Nyll.SchemeTheory.Modules.Tensor.Monoidal
public import Nyll.SchemeTheory.Modules.Tensor.TensorPowers
public import Nyll.SchemeTheory.Modules.ProjectivePresentation.ProjectivePresentation
public import Nyll.SchemeTheory.Cohomology.Cech.OrderedAffineCoverCech
public import Nyll.SchemeTheory.Cohomology.Sheaves.ModuleSheafPresheaf
public import Nyll.SchemeTheory.Modules.Tensor.TensorPowerIsomorphisms
public import Nyll.SchemeTheory.Modules.FiniteType.FiniteBySections
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Projective.InvertibleTensorPow
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Projective.AwayFiniteBySectionsTensorPow
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Projective.FiniteBySectionsMemFinsetAway

import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.Choose

/-! # Uniform degrees for finite presentations by sections -/

@[expose] public section

universe u

open CategoryTheory MonoidalCategory

namespace AlgebraicGeometry.Scheme.Modules

private theorem finiteDegreeCover {R : Type u} [CommRing R]
    (g : PrimeSpectrum R → R) (avoid : ∀ x, g x ∉ x.asIdeal)
    (degree : PrimeSpectrum R → ℕ) (pos : ∀ x, 0 < degree x) :
    ∃ (s : Finset R) (N : ℕ), Ideal.span (s : Set R) = ⊤ ∧
      ∀ r ∈ s, ∃ x b, g x = r ∧ 0 < b ∧ N = degree x * b := by
  classical
  have cover : Ideal.span (Set.range g) = ⊤ := by
    by_contra bad
    obtain ⟨m, hm, le⟩ := Ideal.exists_le_maximal _ bad
    let x : PrimeSpectrum R := ⟨m, hm.isPrime⟩
    exact avoid x (le (Ideal.subset_span (Set.mem_range_self x)))
  obtain ⟨s, sub, spans⟩ := (Ideal.span_eq_top_iff_finite _).mp cover
  let point (r : s) := (sub r.property).choose
  let bound := s.attach.sup (fun r => degree (point r))
  refine ⟨s, bound.factorial, spans, ?_⟩
  intro r hr
  let i : s := ⟨r, hr⟩
  have le : degree (point i) ≤ bound :=
    Finset.le_sup (f := fun j => degree (point j)) (Finset.mem_attach s i)
  obtain ⟨b, hb⟩ := Nat.dvd_factorial (pos _) le
  refine ⟨point i, b, (sub i.property).choose_spec, Nat.pos_of_ne_zero ?_, hb⟩
  intro zero
  exact (Nat.factorial_pos bound).ne' (hb.trans (by rw [zero, mul_zero]))

theorem exists_finiteBySections_tensorPow_of_forall_geometricFibre
    (R : Type u) [CommRing R] [IsNoetherianRing R] {X : Scheme.{u}} (f : X ⟶ Spec (.of R))
    [IsProper f] [Flat f] (L : X.Modules) (hL : Scheme.Modules.IsInvertible L)
    (hfin : ∀ (𝒰 : X.OrderedAffineCover) (n : ℕ), (toOModulePresheaf f (L.tensorPow
      n)).CechFinite 𝒰)
    (hfib : ∀ (K : Type u) [Field K] [IsAlgClosed K] [Algebra R K], ∃ n : ℕ,
      Scheme.Modules.FiniteBySections
          ((Scheme.Modules.pullback
              (Limits.pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap R K))))).obj
                (L.tensorPow n))
          (Limits.pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap R K)))) ∧
      ∀ 𝒲 : (Limits.pullback f (Spec.map (CommRingCat.ofHom (algebraMap R K)))).OrderedAffineCover,
        Subsingleton
          ((toOModulePresheaf (Limits.pullback.snd f (Spec.map (CommRingCat.ofHom
            (algebraMap R K))))
              ((Scheme.Modules.pullback
                  (Limits.pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap R K))))).obj
                (L.tensorPow n))).HSucc 𝒲 0)) :
    ∃ n : ℕ, Scheme.Modules.FiniteBySections (L.tensorPow n) f := by
  classical
  choose g avoids d positive presents using
    exists_away_finiteBySections_tensorPow_of_forall_geometricFibre R f L hL hfin hfib
  obtain ⟨s, N, spans, multiple⟩ := finiteDegreeCover g avoids d positive
  refine ⟨N, FiniteBySections.of_forall_mem_finset_away f _ (hL.tensorPow N) s spans ?_⟩
  intro r hr
  obtain ⟨x, b, rfl, hb, eq⟩ := multiple r hr
  let p := Limits.pullback.fst f (Spec.map (CommRingCat.ofHom
    (algebraMap R (Localization.Away (g x)))))
  have start := (presents x).of_iso (nonempty_pullback_tensorPow_iso p L (d x)).some
  have raised := start.tensorPow hb
  rw [eq]
  exact raised.of_iso ((nonempty_tensorPow_mul_iso ((pullback p).obj L) (d x) b).some.symm ≪≫
    (nonempty_pullback_tensorPow_iso p L _).some.symm)

end AlgebraicGeometry.Scheme.Modules

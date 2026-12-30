/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ModuliOfCurves.Belyi.Quadratic
public import Nyll.ModuliOfCurves.Belyi.Existence

/-!
# Rigidity of a semilinear action on the polynomial covers

For each algebraic number a we use one polynomial and the three arrows into
its cover obtained by adjoining square roots of x, x − 1 and x − a.
The first two arrows fix an affine coordinate. The third recovers a.
-/

@[expose] public noncomputable section

namespace Nyll.ModuliOfCurves.Belyi

open Polynomial

variable {K : Type*} [Field K] [CharZero K]

omit [CharZero K] in
private theorem res_quadratic (p : K[X]) (s : K) :
    res p (quadratic s) = variableX p ^ 2 + constants p s := by
  rw [quadratic, map_add, map_pow]
  rfl

private theorem eval_of_commuting_lift {p u : K[X]} {s : K}
    (σ : K →+* K) (f : Coords p →+* Coords p)
    (g : Coords (p.comp (quadratic s)) →+* Coords (p.comp (quadratic s)))
    (h : (p.comp (quadratic s)).natDegree ≠ 0) (hu : res p u = f (variableX p))
    (hc : ∀ a, g (constants _ a) = constants _ (σ a))
    (ht : g (res _ (p.comp (quadratic s))) = res _ (p.comp (quadratic s)))
    (hn : g.comp (substitute p (quadratic s)) = (substitute p (quadratic s)).comp f) :
    u.eval s = σ s := by
  obtain ⟨v, hv, hd⟩ := affine_lift h σ g hc ht
  apply eval_of_quadratic_lift hd
  apply res_injective h
  have he := DFunLike.congr_fun hn (variableX p)
  rw [RingHom.comp_apply, RingHom.comp_apply, substitute_X, res_quadratic,
    map_add, map_pow, hc, ← hv, ← hu, substitute_res] at he
  rw [map_add, map_pow]
  exact he.symm

/-- Any compatible lifts of a coefficient endomorphism to the Belyi covers
of the polynomial line force it to fix every algebraic number. -/
theorem fixed_of_natural_lifts [Algebra.IsAlgebraic ℚ K] (σ : K →+* K)
    (f : ∀ p : K[X], IsBelyiPolynomial p → Coords p →+* Coords p)
    (hc : ∀ p hp a, f p hp (constants p a) = constants p (σ a))
    (ht : ∀ p hp, f p hp (res p p) = res p p)
    (hn : ∀ (p : K[X]) hp (q : K[X]) hq, (f (p.comp q) hq).comp (substitute p q) =
      (substitute p q).comp (f p hp)) (a : K) : σ a = a := by
  let S : Set K := {0, 1, a}
  have hs : S.Finite := ((Set.finite_singleton a).insert 1).insert 0
  obtain ⟨b, hb⟩ := exists_polynomial S hs
  let p := b.map (algebraMap ℚ K)
  have hp : IsBelyiPolynomial p := hb.mono (Set.empty_subset S)
  obtain ⟨u, hu, hd⟩ := affine_lift hp.1 σ (f p hp) (hc p hp) (ht p hp)
  have he (s : K) (h : s ∈ S) : u.eval s = σ s := by
    have hq : IsBelyiPolynomial (p.comp (quadratic s)) := hb.comp (quadratic_marked h)
    exact eval_of_commuting_lift σ (f p hp) (f _ hq) hq.1 hu (hc _ hq) (ht _ hq)
      (hn p hp _ hq)
  have hX := eq_X_of_fixes_zero_one hd
    ((he 0 (Set.mem_insert ..)).trans (map_zero σ))
    ((he 1 (Set.mem_insert_of_mem _ (Set.mem_insert ..))).trans (map_one σ))
  rw [← he a (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl)), hX, eval_X]

end Nyll.ModuliOfCurves.Belyi

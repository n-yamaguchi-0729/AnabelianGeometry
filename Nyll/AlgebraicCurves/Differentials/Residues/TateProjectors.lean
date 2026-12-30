/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Differentials.Residues.TateChainRule

/-! # Changing the projection in a compressed trace

Work on one fixed subspace. The two compressions of a map preserving
this subspace agree. For the other map their difference factors through
the finite-dimensional principal parts, so the two brackets differ by a
single commutator with a finite-rank operator.
-/

@[expose] public section

noncomputable section

open AlgebraicCurve AlgebraicCurve.Place.CompletionQuotients

namespace ModularCurve.KwF4gRRTate

section CommonSpace

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- Two projections onto a common summand. -/
structure SameRangeIdemProjectors (p q : Module.End K V) : Prop where
  /-- The first operator is idempotent. -/
  idem_pA : ∀ x, p (p x) = p x
  /-- The second operator is idempotent. -/
  idem_pA' : ∀ x, q (q x) = q x
  /-- The two images coincide. -/
  range_eq : LinearMap.range p = LinearMap.range q

variable (A : Submodule K V) (p q f g : Module.End K V)

private def compress (hp : LinearMap.range p = A) : Module.End K A :=
  (p.codRestrict A fun x => hp.le (LinearMap.mem_range_self p x)) ∘ₗ f ∘ₗ A.subtype

private theorem on_common_space (hp : LinearMap.range p = A)
    [FiniteDimensional K (LinearMap.range (tateCommRestrict p f g))] :
    ∃ T : finiteOperators K A, operatorTrace T = tateCommTrace p f g ∧
      T.val = compress A p f hp ∘ₗ compress A p g hp -
        compress A p g hp ∘ₗ compress A p f hp := by
  subst A
  exact ⟨⟨tateCommRestrict p f g, inferInstanceAs
    (FiniteDimensional K (LinearMap.range (tateCommRestrict p f g)))⟩,
    rfl, tateCommRestrict_eq_bracket p f g⟩

theorem trace_independent_on_lattice (hp : LinearMap.range p = A)
    (hq : LinearMap.range q = A) (fixp : ∀ x ∈ A, p x = x) (fixq : ∀ x ∈ A, q x = x)
    (poles : FiniteDimensional K (LinearMap.range ((LinearMap.id - p) ∘ₗ f ∘ₗ A.subtype)))
    (stable : ∀ x ∈ A, g x ∈ A)
    [FiniteDimensional K (LinearMap.range (tateCommRestrict p f g))]
    [FiniteDimensional K (LinearMap.range (tateCommRestrict q f g))] :
    tateCommTrace p f g = tateCommTrace q f g := by
  let Q := q.codRestrict A (fun x => hq.le (LinearMap.mem_range_self q x))
  let H := (LinearMap.id - p) ∘ₗ f ∘ₗ A.subtype
  have finite : FiniteDimensional K (LinearMap.range (Q ∘ₗ H)) := by
    rw [LinearMap.range_comp]
    exact Module.Finite.map _ _
  let d : finiteOperators K A := ⟨Q ∘ₗ H, finite⟩
  have changeF : d.val = compress A q f hq - compress A p f hp := by
    refine LinearMap.ext fun x => Subtype.ext ?_
    change q (f x - p (f x)) = q (f x) - p (f x)
    rw [map_sub, fixq _ (hp.le (LinearMap.mem_range_self p _))]
  have changeG : compress A q g hq = compress A p g hp :=
    LinearMap.ext fun x => Subtype.ext
      ((fixq _ (stable x x.property)).trans (fixp _ (stable x x.property)).symm)
  obtain ⟨P, trP, eqP⟩ := on_common_space A p f g hp
  obtain ⟨R, trR, eqR⟩ := on_common_space A q f g hq
  have defect : P - R = finiteBracket (compress A p g hp) d := by
    apply Subtype.ext
    change P.val - R.val = compress A p g hp ∘ₗ d.val - d.val ∘ₗ compress A p g hp
    rw [eqP, eqR, changeG, changeF]
    rw [LinearMap.comp_sub, LinearMap.sub_comp]
    abel_nf
  rw [← trP, ← trR, ← sub_eq_zero, ← map_sub, defect, trace_bracket]

end CommonSpace

variable {K L : Type*} [Field K] [Field L] [Algebra K L]
variable (u : Place K L) (p : Module.End K u.adicCompletion)

private theorem fixes_integers (same : SameRangeIdemProjectors (tateProj u) p) :
    ∀ x ∈ adicIntegersKSubmod u, p x = x := by
  rw [← range_tateProj, same.range_eq]
  rintro _ ⟨x, rfl⟩
  exact same.idem_pA' x

/-- Finite rank of restricted commutators for a projector onto the same lattice. -/
def KwF4gRRTateCommFiniteGen : Prop :=
  SameRangeIdemProjectors (tateProj u) p → ∀ x y : u.adicCompletion,
    FiniteDimensional K (LinearMap.range (tateCommRestrict p (lmulK u x) (lmulK u y)))

theorem finiteDimensional_principalPart_pA'_range [u.FiniteResidue]
    (h : SameRangeIdemProjectors (tateProj u) p) (x : u.adicCompletion) :
    FiniteDimensional K (LinearMap.range
      ((LinearMap.id - p) ∘ₗ lmulK u x ∘ₗ (adicIntegersKSubmod u).subtype)) := by
  let T := lmulK u x ∘ₗ (adicIntegersKSubmod u).subtype
  have eq : (LinearMap.id - p) ∘ₗ T =
      (LinearMap.id - p) ∘ₗ ((LinearMap.id - tateProj u) ∘ₗ T) := by
    apply LinearMap.ext
    intro a
    have ht := fixes_integers u p h _ (tateProj_mem_integers u (T a))
    change T a - p (T a) = T a - tateProj u (T a) - p (T a - tateProj u (T a))
    rw [map_sub, ht]
    abel
  have := finiteDimensional_principalPart_range u x
  change FiniteDimensional K (LinearMap.range ((LinearMap.id - p) ∘ₗ T))
  rw [eq, LinearMap.range_comp]
  exact Module.Finite.map _ _

theorem commFiniteGen [u.FiniteResidue] : KwF4gRRTateCommFiniteGen u p := by
  intro same x y
  exact finite_compression (p := p) (f := lmulK u x) (g := lmulK u y)
    (LinearMap.ext fun a => mul_left_comm x y a)
    (same.range_eq.symm.trans (range_tateProj u)).le
    (finiteDimensional_principalPart_pA'_range u p same x)
    (finiteDimensional_principalPart_pA'_range u p same y)

/-- Independence of the commutator trace from the choice of lattice projector. -/
def KwF4gRRTateProjectorIndep (K L : Type*) [Field K] [Field L] [Algebra K L] : Prop :=
  ∀ (v : Place K L) (q : Module.End K v.adicCompletion),
    SameRangeIdemProjectors (tateProj v) q → ∀ x y : v.adicCompletion,
    y ∈ v.adicCompletionIntegers →
    ∀ [FiniteDimensional K (LinearMap.range (tateCommRestrict (tateProj v) (lmulK v x)
      (lmulK v y)))]
      [FiniteDimensional K (LinearMap.range (tateCommRestrict q (lmulK v x) (lmulK v y)))],
      tateCommTrace (tateProj v) (lmulK v x) (lmulK v y) = tateCommTrace q (lmulK v x) (lmulK v y)

theorem projectorIndep [∀ v : Place K L, v.FiniteResidue] : KwF4gRRTateProjectorIndep K L := by
  intro v q same x y hy _ _
  exact trace_independent_on_lattice (adicIntegersKSubmod v) (tateProj v) q (lmulK v x) (lmulK v y)
    (range_tateProj v) (same.range_eq.symm.trans (range_tateProj v))
    (fun _ h => tateProj_of_mem v h) (fixes_integers v q same)
    (finiteDimensional_principalPart_range v x) (fun z h => by
      change z ∈ v.adicCompletionIntegers at h
      change y ∈ v.adicCompletionIntegers at hy
      have mem := mul_mem hy h
      exact mem)

end ModularCurve.KwF4gRRTate

end

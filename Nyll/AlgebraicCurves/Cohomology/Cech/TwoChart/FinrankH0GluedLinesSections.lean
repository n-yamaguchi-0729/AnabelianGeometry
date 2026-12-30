/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.Algebra.Subalgebra.Prod
public import Mathlib.Algebra.MonoidAlgebra.Support
public import Mathlib.Algebra.Module.Submodule.Ker
public import Mathlib.Algebra.Polynomial.Degree.Operations
public import Mathlib.Algebra.Polynomial.Eval.SMul
public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.Data.Finsupp.Defs
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.RingTheory.Polynomial.Basic
public import Mathlib.RingTheory.Polynomial.DegreeLT
public import Mathlib.Tactic.Push
public import Nyll.AlgebraicCurves.Cohomology.Cech.TwoChart.GluedLines

public import Nyll.AlgebraicCurves.Cohomology.SubmoduleLayers

/-! # Global sections of two lines as a kernel of evaluations

Laurent pairs extending across both ends are pairs of bounded
polynomials. The gluing equations impose one linear constraint per node.
-/

@[expose] public noncomputable section

open LaurentPolynomial Polynomial TwoChartCech
universe u

namespace AlgebraicCurves.Cohomology.Cech.Proofs.GluedLinesH0OneH1Zero.TwoChartCech.GluedLinesMain

variable {k : Type u} [Field k]

theorem toLaurent_mem_polyPart (p : k[X]) : toLaurent p ∈ polyPart k := by
  rw [mem_polyPart_iff, support_coeff_toLaurent]
  exact Finset.forall_mem_map.mpr fun i _ => Int.natCast_nonneg i

theorem trunc_coeff (f : k[T;T⁻¹]) (n : ℤ) (hn : 0 ≤ n) :
    (toLaurent (trunc f)).coeff n = f.coeff n := by
  lift n to ℕ using hn
  rw [coeff_toLaurent]
  exact Finsupp.mapDomain_apply_of_injective Nat.cast_injective
    (AddMonoidAlgebra.coeff (trunc f)) n

theorem toLaurent_trunc_of_mem_polyPart {f : k[T;T⁻¹]} (hf : f ∈ polyPart k) :
    toLaurent (trunc f) = f := by
  apply LaurentPolynomial.ext
  intro n
  rcases le_or_gt 0 n with h | h
  · exact trunc_coeff f n h
  · have neg (z : k[T;T⁻¹]) (hz : z ∈ polyPart k) : z.coeff n = 0 :=
      Finsupp.notMem_support_iff.mp fun m => h.not_ge (hz n m)
    exact (neg _ (toLaurent_mem_polyPart _)).trans (neg f hf).symm

theorem mul_T_mem_invPolyPart_iff (f : k[T;T⁻¹]) (j : ℤ) :
    f * T j ∈ invPolyPart k ↔ ∀ d ∈ f.coeff.support, d + j ≤ 0 := by
  rw [mem_invPolyPart_iff, show (T j : k[T;T⁻¹]) = AddMonoidAlgebra.single j 1 from rfl,
    AddMonoidAlgebra.support_coeff_mul_single f 1 (fun a => by rw [mul_one]) j]
  exact Finset.forall_mem_map

theorem bounded_iff (p : k[X]) (n : ℤ) :
    toLaurent p * T (-n) ∈ invPolyPart k ↔ p ∈ degreeLT k (n + 1).toNat := by
  rw [mul_T_mem_invPolyPart_iff, support_coeff_toLaurent, Finset.forall_mem_map,
    mem_degreeLT, Polynomial.degree_lt_iff_coeff_zero]
  simp only [Nat.castEmbedding_apply, Polynomial.mem_support_iff]
  constructor
  · intro h i hi
    by_contra ne
    have := h i ne
    omega
  · intro h i hi
    have : i < (n + 1).toNat := lt_of_not_ge (fun ge => hi (h i ge))
    omega

theorem toLaurent_mul_T_mem_invPolyPart_iff_degree_lt (p : k[X]) (d : ℕ) :
    toLaurent p * T (-((d : ℤ) - 1)) ∈ invPolyPart k ↔ p.degree < d := by
  rw [bounded_iff, sub_add_cancel, Int.toNat_natCast, mem_degreeLT]

end AlgebraicCurves.Cohomology.Cech.Proofs.GluedLinesH0OneH1Zero.TwoChartCech.GluedLinesMain

namespace AlgebraicCurves.Cohomology.Cech.Proofs.GluedLinesH0NegativeTwist.GLH0Neg

theorem levalUnit_toLaurent {k : Type u} [Field k] (u : kˣ) (p : k[X]) :
    levalUnit k u (toLaurent p) = p.eval (u : k) :=
  LaurentPolynomial.eval₂_toLaurent (RingHom.id k) u p

end AlgebraicCurves.Cohomology.Cech.Proofs.GluedLinesH0NegativeTwist.GLH0Neg

open AlgebraicCurves.Cohomology.Cech.Proofs.GluedLinesH0OneH1Zero.TwoChartCech.GluedLinesMain
open AlgebraicCurves.Cohomology.Cech.Proofs.GluedLinesH0NegativeTwist.GLH0Neg

namespace TwoChartCech
namespace Nodes

variable {k : Type u} [Field k] {s : ℕ}

/-- Laurent polynomials on the two components. -/
abbrev Pair (k : Type u) [Field k] := k[T;T⁻¹] × k[T;T⁻¹]
/-- Polynomials of degree at most the given integer. -/
abbrev Window (k : Type u) [Field k] (n : ℤ) := ↥(degreeLT k (n + 1).toNat)

/-- View a bounded polynomial as a Laurent polynomial. -/
def embed (k : Type u) [Field k] (n : ℤ) : Window k n →ₗ[k] k[T;T⁻¹] :=
  let i : k[X] →ₐ[k] k[T;T⁻¹] :=
    { toRingHom := Polynomial.toLaurent
      commutes' := fun c => Polynomial.toLaurent_C c }
  i.toLinearMap.comp (degreeLT k (n + 1).toNat).subtype

theorem embed_apply {n : ℤ} (p : Window k n) : embed k n p = toLaurent p.val :=
  rfl

theorem image {z : k[T;T⁻¹]} {n : ℤ} (hp : z ∈ polyPart k)
    (hb : z * T (-n) ∈ invPolyPart k) : ∃ p : Window k n, embed k n p = z := by
  have eq := toLaurent_trunc_of_mem_polyPart hp
  exact ⟨⟨trunc z, (bounded_iff _ n).mp (by rw [eq]; exact hb)⟩, (embed_apply _).trans eq⟩

theorem interpolate (a : Fin s → kˣ) (ha : Function.Injective a) {n : ℤ} (hn : (s : ℤ) ≤ n + 1)
    (r : Fin s → k) : ∃ p : Window k n, ∀ i, levalUnit k (a i) (embed k n p) = r i := by
  let v (i) := (a i : k)
  have inj : Function.Injective v := Units.val_injective.comp ha
  let p := Lagrange.interpolate Finset.univ v r
  have bound := Lagrange.degree_interpolate_lt r (inj.injOn (s := ↑(Finset.univ : Finset (Fin s))))
  rw [Finset.card_univ, Fintype.card_fin] at bound
  have h : s ≤ (n + 1).toNat := by omega
  refine ⟨⟨p, mem_degreeLT.mpr (bound.trans_le (by exact_mod_cast h))⟩, fun i => ?_⟩
  rw [embed_apply, levalUnit_toLaurent]
  exact Lagrange.eval_interpolate_at_node r inj.injOn (Finset.mem_univ i)

variable (a b lam : Fin s → kˣ)

/-- Differences of the two evaluations at the nodes. -/
def difference : Pair k →ₗ[k] (Fin s → k) :=
  LinearMap.pi fun i => (nodeEvaluation k (a i)).toLinearMap.comp (LinearMap.fst k _ _) -
    (lam i : k) • (nodeEvaluation k (b i)).toLinearMap.comp (LinearMap.snd k _ _)

theorem glued (z : Pair k) : GluedCond a b lam z ↔ difference a b lam z = 0 :=
  ⟨fun h => funext fun i => sub_eq_zero.mpr (h i), fun h i => sub_eq_zero.mp (congrFun h i)⟩

/-- Sections regular on the first chart. -/
def positive : Submodule k (Pair k) := (gluedLinesM0 k a b lam).restrictScalars k
/-- Sections satisfying the overlap conditions. -/
def overlap : Submodule k (Pair k) := (gluedLinesM01 k a b lam).restrictScalars k
/-- Sections regular in the coordinates at infinity. -/
def infinity (n m : ℤ) : Submodule k (Pair k) := (gluedLinesM1 k a b lam n m).restrictScalars k

variable (n m : ℤ)

/-- The linear description of global sections by chart data. -/
def H0 : ↥(gluedLinesSections k a b lam n m).H0 ≃ₗ[k]
    ↥(infinity a b lam n m ⊓ positive a b lam) := by
  let S := gluedLinesSections k a b lam n m
  let glue : ↥(infinity a b lam n m ⊓ positive a b lam) →ₗ[k] ↥S.H0 :=
    { toFun z := ⟨(⟨z.val, z.property.2⟩, ⟨z.val, z.property.1⟩), (S.mem_H0_iff _).mpr rfl⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine (LinearEquiv.ofBijective glue ⟨fun x y eq =>
    Subtype.ext (congrArg (fun p : ↥S.H0 => p.val.1.val) eq), ?_⟩).symm
  intro z
  have eq : z.val.1.val = z.val.2.val := congrArg Subtype.val ((S.mem_H0_iff _).mp z.property)
  exact ⟨⟨z.val.1.val, eq.symm ▸ z.val.2.property, z.val.1.property⟩,
    Subtype.ext (Prod.ext rfl (Subtype.ext eq))⟩

/-- Linear gluing conditions on bounded polynomials. -/
def conditions := (difference a b lam).comp ((embed k n).prodMap (embed k m))

theorem pos {d : ℤ} (p : Window k d) : embed k d p ∈ polyPart k := by
  rw [embed_apply]
  exact toLaurent_mem_polyPart _

theorem bound {d : ℤ} (p : Window k d) : embed k d p * T (-d) ∈ invPolyPart k := by
  rw [embed_apply, bounded_iff]
  exact p.property

/-- Global sections as the kernel of the gluing map. -/
def H0ker : ↥(LinearMap.ker (conditions a b lam n m)) ≃ₗ[k]
    ↥(gluedLinesSections k a b lam n m).H0 := by
  let e := (embed k n).prodMap (embed k m)
  let φ := (e.comp (LinearMap.ker (conditions a b lam n m)).subtype).codRestrict
    (infinity a b lam n m ⊓ positive a b lam) (fun z => by
      have h : GluedCond a b lam (e z.val) := (glued _ _ _ _).mpr z.property
      exact ⟨⟨h, bound z.val.1, bound z.val.2⟩, h, Subalgebra.mem_prod.mpr
        ⟨pos z.val.1, pos z.val.2⟩⟩)
  refine (LinearEquiv.ofBijective φ ⟨?_, ?_⟩).trans (H0 a b lam n m).symm
  · have inj (d) : Function.Injective (embed k d) := by
      intro x y h
      rw [embed_apply, embed_apply] at h
      exact Subtype.ext (Polynomial.toLaurent_injective h)
    intro x y eq
    have same : e x.val = e y.val := congrArg Subtype.val eq
    exact Subtype.ext (Prod.ext (inj n (congrArg Prod.fst same)) (inj m (congrArg Prod.snd same)))
  · intro z
    obtain ⟨x, hx⟩ := image (Subalgebra.mem_prod.mp z.property.2.2).1 z.property.1.2.1
    obtain ⟨y, hy⟩ := image (Subalgebra.mem_prod.mp z.property.2.2).2 z.property.1.2.2
    have eq : e (x, y) = z.val := Prod.ext hx hy
    refine ⟨⟨(x, y), ?_⟩, Subtype.ext eq⟩
    change difference a b lam (e (x, y)) = 0
    rw [eq]
    exact (glued _ _ _ _).mp z.property.1.1

theorem rank :
    Module.finrank k (LinearMap.range (conditions a b lam n m)) +
      Module.finrank k ↥(gluedLinesSections k a b lam n m).H0 =
      (n + 1).toNat + (m + 1).toNat := by
  rw [← (H0ker a b lam n m).finrank_eq, LinearMap.finrank_range_add_finrank_ker,
    Module.finrank_prod, (degreeLTEquiv k _).finrank_eq, (degreeLTEquiv k _).finrank_eq,
    Module.finrank_fin_fun, Module.finrank_fin_fun]

theorem conditions_surjective (ha : Function.Injective a) (hn : (s : ℤ) ≤ n + 1) :
    Function.Surjective (conditions a b lam n m) := by
  intro r
  obtain ⟨p, hp⟩ := interpolate a ha hn r
  refine ⟨(p, 0), funext fun i => ?_⟩
  change levalUnit k (a i) (embed k n p) - (lam i : k) * levalUnit k (b i) (embed k m 0) = r i
  rw [map_zero, map_zero, mul_zero, sub_zero, hp]

theorem rank_of_large (ha : Function.Injective a) (hn : (s : ℤ) ≤ n + 1) :
    s + Module.finrank k ↥(gluedLinesSections k a b lam n m).H0 =
      (n + 1).toNat + (m + 1).toNat := by
  have h := rank a b lam n m
  rwa [LinearMap.range_eq_top.mpr (conditions_surjective a b lam n m ha hn),
    finrank_top, Module.finrank_fin_fun] at h

end Nodes

theorem finrank_H0_gluedLinesSections_of_sub_one_le_of_neg
    (k : Type u) [Field k] {s : ℕ} (a b lam : Fin s → kˣ) (ha : Function.Injective a) (n m : ℤ)
    (hn : (s : ℤ) - 1 ≤ n) (hm : m < 0) :
    Module.finrank k ↥(gluedLinesSections k a b lam n m).H0 = (n + 1 - s).toNat := by
  have := Nodes.rank_of_large a b lam n m ha (by omega)
  omega

end TwoChartCech

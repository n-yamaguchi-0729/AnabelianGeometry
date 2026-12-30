/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.RingTheory.Localization.Module
public import Nyll.AlgebraicCurves.Differentials.Residues.TateProjectors
public import Nyll.AlgebraicCurves.Differentials.Residues.TateChainRule
public import Nyll.AlgebraicCurves.FunctionFields.NormTrace.CompletionTraceSumSeparable

/-! # Tate residues in a separable extension

Use an integral basis to split the lattice over the smaller completion.
The second multiplication operator preserves each coordinate. Consequently
the diagonal of the compressed commutator uses only the diagonal entries of
the first multiplication operator. Their sum is the field trace.
-/

@[expose] public section

noncomputable section

open AlgebraicCurve AlgebraicCurve.Place AlgebraicCurve.Place.CompletionQuotients
open ModularCurve.KwF4gRRTate

namespace ModularCurve.KwF4gRRTate

section Splitting

variable {K U V ι : Type*} [Field K] [AddCommGroup U] [Module K U]
  [AddCommGroup V] [Module K V] [Fintype ι]

/-- A resolution of the identity computes traces without choosing bases of the
ambient spaces. Only the operator being traced must have finite rank. -/
theorem trace_resolution (T : Module.End K V) [FiniteDimensional K (LinearMap.range T)]
    (a : ι → U →ₗ[K] V) (b : ι → V →ₗ[K] U) (split : ∀ x, ∑ i, a i (b i x) = x)
    (D : ι → Module.End K U) [∀ i, FiniteDimensional K (LinearMap.range (D i))]
    (diag : ∀ i, b i ∘ₗ T ∘ₗ a i = D i) :
    finrankTrace T = ∑ i, finrankTrace (D i) := by
  let t : finiteOperators K V := ⟨T, inferInstanceAs (FiniteDimensional K (LinearMap.range T))⟩
  let row (i : ι) : finiteOperators K V :=
    ⟨(T ∘ₗ a i) ∘ₗ b i, finite_right_product (a i ∘ₗ b i) t⟩
  have rows : ∑ i, row i = t := by
    refine Subtype.ext ?_
    change (finiteOperators K V).subtype (∑ i, row i) = T
    rw [map_sum]
    refine LinearMap.ext fun x => ?_
    rw [LinearMap.sum_apply]
    change ∑ i, T (a i (b i x)) = T x
    rw [← map_sum, split]
  change operatorTrace t = _
  rw [← rows, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have : FiniteDimensional K (LinearMap.range ((T ∘ₗ a i) ∘ₗ b i)) := (row i).property
  have : FiniteDimensional K (LinearMap.range (b i ∘ₗ T ∘ₗ a i)) := by
    rw [diag]
    infer_instance
  exact (finrankTrace_comp_comm (b i) (T ∘ₗ a i)).trans (finrankTrace_congr (diag i))

/-- Compute the compression along a splitting intertwining the projections and
the second endomorphism. The first endomorphism need not preserve the summands. -/
theorem trace_compression_resolution (p f g : Module.End K V) (q h : Module.End K U)
    (a : ι → U →ₗ[K] V) (b : ι → V →ₗ[K] U) (split : ∀ x, ∑ i, a i (b i x) = x)
    (pa : ∀ i x, p (a i x) = a i (q x)) (bp : ∀ i y, b i (p y) = q (b i y))
    (ga : ∀ i x, g (a i x) = a i (h x)) (bg : ∀ i y, b i (g y) = h (b i y))
    (d : ι → Module.End K U) (diag : ∀ i x, b i (f (a i x)) = d i x)
    [FiniteDimensional K (LinearMap.range (tateCommRestrict p f g))]
    [∀ i, FiniteDimensional K (LinearMap.range (tateCommRestrict q (d i) h))] :
    tateCommTrace p f g = ∑ i, tateCommTrace q (d i) h := by
  let A (i : ι) : LinearMap.range q →ₗ[K] LinearMap.range p :=
    ((a i).domRestrict (LinearMap.range q)).codRestrict _ (by
      rintro ⟨_, x, rfl⟩
      exact ⟨a i x, pa i x⟩)
  let B (i : ι) : LinearMap.range p →ₗ[K] LinearMap.range q :=
    ((b i).domRestrict (LinearMap.range p)).codRestrict _ (by
      rintro ⟨_, y, rfl⟩
      exact ⟨b i y, (bp i y).symm⟩)
  refine trace_resolution (tateCommRestrict p f g) A B ?_
    (fun i => tateCommRestrict q (d i) h) ?_
  · intro y
    refine Subtype.ext ?_
    change (LinearMap.range p).subtype (∑ i, A i (B i y)) = y.val
    rw [map_sum]
    exact split y.val
  · intro i
    refine LinearMap.ext fun x => Subtype.ext ?_
    change b i (tateComm p f g (a i x.val)) = tateComm q (d i) h x.val
    rw [tateComm_apply, tateComm_apply, map_sub, bp, bp, ga, pa, diag, bg, bp, diag]

end Splitting

section Coordinates

variable {K U V ι : Type*} [Field K] [Field U] [Field V] [Algebra K U]
  [Algebra K V] [Algebra U V] [IsScalarTower K U V] [Fintype ι]
  (b : Module.Basis ι U V) (q : Module.End K U)

/-- Project every coefficient in the chosen basis. -/
def coordinateProjection : Module.End K V :=
  let e := b.equivFun.restrictScalars K
  e.symm.toLinearMap ∘ₗ LinearMap.pi (fun i => q ∘ₗ LinearMap.proj i) ∘ₗ e.toLinearMap

theorem coordinateProjection_repr (x : V) (i : ι) :
    b.repr (coordinateProjection b q x) i = q (b.repr x i) := by
  change b.equivFun (b.equivFun.symm (fun j => q (b.equivFun x j))) i = q (b.equivFun x i)
  rw [LinearEquiv.apply_symm_apply]

theorem coordinateProjection_smul (x : U) (i : ι) :
    coordinateProjection b q (x • b i) = q x • b i := by
  classical
  apply b.repr.injective
  refine Finsupp.ext fun j => ?_
  rw [coordinateProjection_repr, map_smul, map_smul, b.repr_self,
    smul_apply, smul_apply, Finsupp.single_apply]
  by_cases h : j = i
  · simp only [h, ↓reduceIte, smul_eq_mul, mul_one]
  · simp only [h, ↓reduceIte, smul_zero, map_zero]

/-- In the coordinate decomposition, only the diagonal coefficients of multiplication
by the first argument enter the trace. -/
theorem trace_coordinateProjection (x : V) (z : U)
    [FiniteDimensional K (LinearMap.range (tateCommRestrict (coordinateProjection b q)
      (Algebra.lmul K V x) (Algebra.lmul K V (algebraMap U V z))))]
    [∀ i, FiniteDimensional K (LinearMap.range (tateCommRestrict q
      (Algebra.lmul K U (b.repr (x * b i) i)) (Algebra.lmul K U z)))] :
    tateCommTrace (coordinateProjection b q)
      (Algebra.lmul K V x) (Algebra.lmul K V (algebraMap U V z)) =
      ∑ i, tateCommTrace q (Algebra.lmul K U (b.repr (x * b i) i)) (Algebra.lmul K U z) := by
  refine trace_compression_resolution (coordinateProjection b q)
    (Algebra.lmul K V x) (Algebra.lmul K V (algebraMap U V z)) q (Algebra.lmul K U z)
    (fun i => (LinearMap.toSpanSingleton U V (b i)).restrictScalars K)
    (fun i => (b.coord i).restrictScalars K)
    b.sum_repr (fun i y => coordinateProjection_smul b q y i)
    (fun i y => coordinateProjection_repr b q y i) ?_ ?_
    (fun i => Algebra.lmul K U (b.repr (x * b i) i)) ?_
  · intro i y
    change algebraMap U V z * (y • b i) = (z * y) • b i
    rw [← Algebra.smul_def, mul_smul]
  · intro i y
    change b.repr (algebraMap U V z * y) i = z * b.repr y i
    rw [← Algebra.smul_def, map_smul, smul_apply, smul_eq_mul]
  · intro i y
    change b.repr (x * (y • b i)) i = b.repr (x * b i) i * y
    rw [mul_smul_comm, map_smul, smul_apply, smul_eq_mul, mul_comm y]

end Coordinates

section Transfer

variable {K E F : Type*} [Field K] [Field E] [Field F] [Algebra K E] [Algebra K F]
  [Algebra E F] [IsScalarTower K E F] [Algebra.IsIntegral E F]
  (w : Place K F) [FiniteDimensional E F]

/-- Integrality can be tested on all coefficients of a single completion basis. -/
theorem exists_integral_coordinates
    [Algebra.IsSeparable (w.restrict E).adicCompletion w.adicCompletion] :
    ∃ b : Module.Basis (Fin (Module.finrank (w.restrict E).adicCompletionIntegers
        w.adicCompletionIntegers)) (w.restrict E).adicCompletion w.adicCompletion,
      ∀ y, y ∈ w.adicCompletionIntegers ↔
        ∀ i, b.repr y i ∈ (w.restrict E).adicCompletionIntegers := by
  classical
  have : Algebra.IsAlgebraic (w.restrict E).adicCompletion w.adicCompletion :=
    Algebra.IsAlgebraic.of_finite _ _
  have := isIntegralClosure_adicCompletionIntegers E w
  have : Module.IsTorsionFree (w.restrict E).adicCompletionIntegers w.adicCompletion :=
    .trans_faithfulSMul (w.restrict E).adicCompletionIntegers (w.restrict E).adicCompletion
      w.adicCompletion
  have : Module.IsTorsionFree (w.restrict E).adicCompletionIntegers w.adicCompletionIntegers :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr (adicCompletionComapIntegers_injective E w)
  have := IsIntegralClosure.isNoetherian (w.restrict E).adicCompletionIntegers
    (w.restrict E).adicCompletion w.adicCompletion w.adicCompletionIntegers
  have : Module.Finite (w.restrict E).adicCompletionIntegers w.adicCompletionIntegers :=
    Module.IsNoetherian.finite _ _
  have : Module.Free (w.restrict E).adicCompletionIntegers w.adicCompletionIntegers :=
    Module.free_of_finite_type_torsion_free'
  have := IsIntegralClosure.isLocalization (w.restrict E).adicCompletionIntegers
    (w.restrict E).adicCompletion w.adicCompletion w.adicCompletionIntegers
  let c := Module.finBasis (w.restrict E).adicCompletionIntegers w.adicCompletionIntegers
  let b := c.localizationLocalization (w.restrict E).adicCompletion
    (nonZeroDivisors (w.restrict E).adicCompletionIntegers) w.adicCompletion
  refine ⟨b, fun y => ⟨?_, ?_⟩⟩
  · intro hy i
    let z : w.adicCompletionIntegers := ⟨y, hy⟩
    change b.repr (algebraMap w.adicCompletionIntegers w.adicCompletion z) i ∈ _
    rw [Module.Basis.localizationLocalization_repr_algebraMap]
    exact (c.repr z i).property
  · intro hy
    rw [← b.sum_repr y]
    refine sum_mem fun i _ => ?_
    let r : (w.restrict E).adicCompletionIntegers := ⟨_, hy i⟩
    rw [Algebra.smul_def, Module.Basis.localizationLocalization_apply]
    exact mul_mem
      (algebraMap (w.restrict E).adicCompletionIntegers w.adicCompletionIntegers r).property
      (c i).property

/-- The transfer formula holds for every scalar from the completed base DVR. -/
theorem pairing_trace [∀ u : Place K F, u.FiniteResidue]
    [Algebra.IsSeparable (w.restrict E).adicCompletion w.adicCompletion]
    (hf : KwF4gRRTateCommFinite K F) (he : KwF4gRRTateCommFinite K E)
    (x : w.adicCompletion) (z : (w.restrict E).adicCompletion)
    (hz : z ∈ (w.restrict E).adicCompletionIntegers) :
    pairing w hf x (algebraMap (w.restrict E).adicCompletion w.adicCompletion z) =
      pairing (w.restrict E) he
        (Algebra.trace (w.restrict E).adicCompletion w.adicCompletion x) z := by
  classical
  have : IsScalarTower K (w.restrict E).adicCompletion w.adicCompletion :=
    IsScalarTower.of_algebraMap_eq fun c => by
      rw [IsScalarTower.algebraMap_apply K F w.adicCompletion c,
        IsScalarTower.algebraMap_apply K E F c,
        IsScalarTower.algebraMap_apply K E (w.restrict E).adicCompletion c]
      exact adicCompletionComap_algebraMap_algebraMap E w (algebraMap K E c)
  obtain ⟨b, integrality⟩ := exists_integral_coordinates (E := E) w
  let p := coordinateProjection b (tateProj (w.restrict E))
  have into (y) : p y ∈ w.adicCompletionIntegers := by
    refine (integrality _).mpr fun i => ?_
    unfold p
    rw [coordinateProjection_repr]
    exact tateProj_mem_integers _ _
  have fixed (y) (hy : y ∈ w.adicCompletionIntegers) : p y = y := by
    apply b.repr.injective
    refine Finsupp.ext fun i => ?_
    exact (coordinateProjection_repr b (tateProj (w.restrict E)) y i).trans
      (tateProj_of_mem _ ((integrality y).mp hy i))
  have same : SameRangeIdemProjectors (tateProj w) p := by
    refine ⟨fun y => tateProj_of_mem _ (tateProj_mem_integers _ y),
      fun y => fixed _ (into y), ?_⟩
    rw [range_tateProj]
    refine le_antisymm (fun y hy => ⟨y, fixed y hy⟩) ?_
    rintro _ ⟨y, rfl⟩
    exact into y
  let z' := algebraMap (w.restrict E).adicCompletion w.adicCompletion z
  have hz' : z' ∈ w.adicCompletionIntegers :=
    (algebraMap (w.restrict E).adicCompletionIntegers w.adicCompletionIntegers ⟨z, hz⟩).property
  have := hf w x z'
  have := commFiniteGen w p same x z'
  have := fun i => he (w.restrict E) (b.repr (x * b i) i) z
  have tr : Algebra.trace (w.restrict E).adicCompletion w.adicCompletion x =
      ∑ i, b.repr (x * b i) i := by
    rw [Algebra.trace_apply, LinearMap.trace_eq_matrix_trace _ b, Matrix.trace]
    simp only [Matrix.diag_apply, LinearMap.toMatrix_apply]
    rfl
  calc
    _ = tateCommTrace p (lmulK w x) (lmulK w z') := projectorIndep w p same x z' hz'
    _ = ∑ i, pairing (w.restrict E) he (b.repr (x * b i) i) z :=
      trace_coordinateProjection b (tateProj (w.restrict E)) x z
    _ = _ := by
      rw [tr]
      exact (map_sum ((pairing (w.restrict E) he).flip z)
        (fun i => b.repr (x * b i) i) Finset.univ).symm

end Transfer

end ModularCurve.KwF4gRRTate

theorem AlgebraicCurve.tateTraceCompat_of_isSeparable {K F : Type*} [Field K] [Field F]
    [Algebra K F] {E : Type*} [Field E] [Algebra K E] [Algebra E F] [IsScalarTower K E F]
      [Algebra.IsIntegral E F] [Algebra.IsSeparable E F]
        [AlgebraicCurve.HasCanonicalLocalResidueKStar K F]
          [AlgebraicCurve.HasCanonicalLocalResidueKStar K E] [∀ w : AlgebraicCurve.Place K F,
            w.FiniteResidue] [∀ v : AlgebraicCurve.Place K E, v.FiniteResidue] (hfinF :
              ModularCurve.KwF4gRRTate.KwF4gRRTateCommFinite K F) (hfinE :
                ModularCurve.KwF4gRRTate.KwF4gRRTateCommFinite K E) :
                  ModularCurve.KwF4gRRTate.KwF4gRRTateTraceCompat K F E hfinF hfinE := by
  intro _ _ _ v w hw g
  obtain rfl : w.restrict E = v := Place.mem_fiber.mp hw
  have : Algebra.IsSeparable (w.restrict E).adicCompletion w.adicCompletion :=
    Place.isSeparable_fiberCompletion (w.restrict E) ⟨w, Place.restrict_mem_fiber w⟩
  let z := algebraMap E (w.restrict E).adicCompletion (w.restrict E).uniformizer
  have hz : z ∈ (w.restrict E).adicCompletionIntegers :=
    (algebraMap_mem_adicCompletionIntegers_iff _ _).mpr
      ((w.restrict E).integral_iff_order.mpr (by rw [Place.ord_uniformizer]; exact zero_le_one))
  change pairing w hfinF (algebraMap F w.adicCompletion g)
    (algebraMap F w.adicCompletion (algebraMap E F (w.restrict E).uniformizer)) =
      pairing (w.restrict E) hfinE (completionTraceF' E w g) z
  rw [adicCompletionComap_algebraMap_algebraMap E w (w.restrict E).uniformizer]
  exact pairing_trace (E := E) w hfinF hfinE _ z hz

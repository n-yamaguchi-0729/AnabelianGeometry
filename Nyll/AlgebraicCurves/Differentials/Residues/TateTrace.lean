/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.LinearAlgebra.Trace
public import Mathlib.LinearAlgebra.Projection
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.Tactic.Abel
public import Nyll.AlgebraicCurves.Differentials.Residues.Basic
public import Nyll.AlgebraicCurves.Differentials.Regular.Regular
public import Nyll.AlgebraicCurves.Differentials.Local.Uniformizer
public import Nyll.AlgebraicCurves.Places.Completion
public import Nyll.AlgebraicCurves.Places.CompletionQuotientFiniteness

/-! # Compressed operators and residue comparison

A map of finite rank has an ordinary trace on its image. Compress
multiplication operators to the integral lattice of a completion and
apply that trace to their commutator. Finiteness of the complementary
part is controlled by the quotient of a pole window by the lattice.
-/

@[expose] public section

open AlgebraicCurve AlgebraicCurve.Place AlgebraicCurve.Place.CompletionQuotients
open KaehlerDifferential IsDedekindDomain

noncomputable section

namespace ModularCurve.KwF4gRRTate

section Operators

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- A map killing the lattice has finite image on any window finite modulo the lattice. -/
theorem finite_image_modulo {W : Type*} [AddCommGroup W] [Module K W]
    (A P : Submodule K V) (T : V →ₗ[K] W) (zero : A ≤ LinearMap.ker T)
    [FiniteDimensional K (P ⧸ A.comap P.subtype)] :
    FiniteDimensional K (P.map T) := by
  let f : (P ⧸ A.comap P.subtype) →ₗ[K] W :=
    (A.comap P.subtype).liftQ (T.comp P.subtype) (fun _ h => zero h)
  have : FiniteDimensional K (LinearMap.range f) := Module.Finite.range f
  refine Submodule.finiteDimensional_of_le (S₂ := LinearMap.range f) ?_
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨(A.comap P.subtype).mkQ ⟨x, hx⟩, rfl⟩

/-- Trace on the finite-dimensional range of the endomorphism. -/
def finrankTrace (φ : V →ₗ[K] V) [FiniteDimensional K (LinearMap.range φ)] : K :=
  LinearMap.trace K _ (φ.restrict (p := LinearMap.range φ) fun x _ => ⟨x, rfl⟩)

/-- The map intertwining the two composites acts on their respective images. -/
def exchange {M N : Type*} [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
    (f : M →ₗ[K] N) (g : N →ₗ[K] M) :
    LinearMap.range (g ∘ₗ f) →ₗ[K] LinearMap.range (f ∘ₗ g) :=
  (f.domRestrict (LinearMap.range (g ∘ₗ f))).codRestrict _ (by
    rintro ⟨_, x, rfl⟩
    exact ⟨f x, rfl⟩)

variable {M N : Type*} [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N] in
theorem finrankTrace_comp_comm (f : M →ₗ[K] N) (g : N →ₗ[K] M)
    [FiniteDimensional K (LinearMap.range (g ∘ₗ f))]
    [FiniteDimensional K (LinearMap.range (f ∘ₗ g))] :
    finrankTrace (g ∘ₗ f) = finrankTrace (f ∘ₗ g) :=
  LinearMap.trace_comp_comm' (exchange f g) (exchange g f)

theorem finrankTrace_eq_trace_on_superspace
    (φ : V →ₗ[K] V) (W : Submodule K V) [FiniteDimensional K W]
    (hrange : LinearMap.range φ ≤ W) (hW : ∀ x ∈ W, φ x ∈ W) :
    have : FiniteDimensional K (LinearMap.range φ) :=
      Submodule.finiteDimensional_of_le hrange
    finrankTrace φ = LinearMap.trace K W (φ.restrict hW) :=
  have : FiniteDimensional K (LinearMap.range φ) := Submodule.finiteDimensional_of_le hrange
  LinearMap.trace_comp_comm' (Submodule.inclusion hrange) (φ.rangeRestrict.domRestrict W)

theorem finrankTrace_congr {φ ψ : V →ₗ[K] V}
    [hφ : FiniteDimensional K (LinearMap.range φ)]
    [hψ : FiniteDimensional K (LinearMap.range ψ)]
    (h : φ = ψ) : finrankTrace φ = finrankTrace ψ := by
  cases h
  rfl

theorem range_sub_le (φ ψ : V →ₗ[K] V) :
    LinearMap.range (φ - ψ) ≤ LinearMap.range φ ⊔ LinearMap.range ψ := by
  rintro _ ⟨x, rfl⟩
  exact sub_mem (show φ x ∈ LinearMap.range φ ⊔ LinearMap.range ψ from
    Submodule.mem_sup_left ⟨x, rfl⟩) (Submodule.mem_sup_right ⟨x, rfl⟩)

scoped instance instFinDimRangeSub (φ ψ : V →ₗ[K] V)
    [FiniteDimensional K (LinearMap.range φ)]
    [FiniteDimensional K (LinearMap.range ψ)] :
    FiniteDimensional K (LinearMap.range (φ - ψ)) := by
  have := Submodule.finiteDimensional_sup (LinearMap.range φ) (LinearMap.range ψ)
  exact Submodule.finiteDimensional_of_le (range_sub_le φ ψ)

/-- Compute traces of a finite family on the same finite subspace. -/
theorem trace_in_window (W : Submodule K V) [FiniteDimensional K W]
    (T : V →ₗ[K] V) [FiniteDimensional K (LinearMap.range T)]
    (inside : LinearMap.range T ≤ W) :
    finrankTrace T = LinearMap.trace K W ((T.codRestrict W fun x => inside ⟨x,
      rfl⟩).domRestrict W) :=
  finrankTrace_eq_trace_on_superspace T W inside (fun x _ => inside ⟨x, rfl⟩)

theorem finrankTrace_sub (φ ψ : V →ₗ[K] V)
    [FiniteDimensional K (LinearMap.range φ)] [FiniteDimensional K (LinearMap.range ψ)] :
    finrankTrace φ - finrankTrace ψ = finrankTrace (φ - ψ) := by
  let W : Submodule K V := LinearMap.range φ ⊔ LinearMap.range ψ
  have : FiniteDimensional K W := Submodule.finiteDimensional_sup _ _
  rw [trace_in_window W φ le_sup_left, trace_in_window W ψ le_sup_right,
    trace_in_window W (φ - ψ) (range_sub_le φ ψ), ← map_sub] ; rfl

theorem trace_sum_pair (φ ψ : V →ₗ[K] V)
    [FiniteDimensional K (LinearMap.range φ)] [FiniteDimensional K (LinearMap.range ψ)]
    [FiniteDimensional K (LinearMap.range (φ + ψ))] :
    finrankTrace (φ + ψ) = finrankTrace φ + finrankTrace ψ := by
  let W : Submodule K V := LinearMap.range φ ⊔ LinearMap.range ψ
  have : FiniteDimensional K W := Submodule.finiteDimensional_sup _ _
  have bound : LinearMap.range (φ + ψ) ≤ W := by
    rintro _ ⟨x, rfl⟩
    exact Submodule.mem_sup.mpr ⟨_, ⟨x, rfl⟩, _, ⟨x, rfl⟩, rfl⟩
  rw [trace_in_window W (φ + ψ) bound, trace_in_window W φ le_sup_left,
    trace_in_window W ψ le_sup_right, ← map_add] ; rfl

/-- The commutator used in Tate's residue formula. -/
def tateComm (pA φ ψ : V →ₗ[K] V) : V →ₗ[K] V :=
  (pA ∘ₗ φ) ∘ₗ (pA ∘ₗ ψ) - (pA ∘ₗ ψ) ∘ₗ (pA ∘ₗ φ)

theorem tateComm_apply (pA φ ψ : V →ₗ[K] V) (x : V) :
    tateComm pA φ ψ x = pA (φ (pA (ψ x))) - pA (ψ (pA (φ x))) := rfl

theorem tateComm_mem_range (pA φ ψ : V →ₗ[K] V) (x : V) :
    tateComm pA φ ψ x ∈ LinearMap.range pA :=
  ⟨φ (pA (ψ x)) - ψ (pA (φ x)), map_sub pA _ _⟩

theorem tateComm_antisymm (pA φ ψ : V →ₗ[K] V) :
    tateComm pA φ ψ = - tateComm pA ψ φ :=
  (neg_sub _ _).symm

/-- The compressed operator is formed in the codomain of the projection. -/
def tateCommRestrict (pA φ ψ : V →ₗ[K] V) :
    LinearMap.range pA →ₗ[K] LinearMap.range pA :=
  ((pA.rangeRestrict ∘ₗ φ) ∘ₗ (pA ∘ₗ ψ) -
    (pA.rangeRestrict ∘ₗ ψ) ∘ₗ (pA ∘ₗ φ)).domRestrict (LinearMap.range pA)

/-- Finite-rank trace of the Tate commutator. -/
def tateCommTrace (pA φ ψ : V →ₗ[K] V)
    [FiniteDimensional K (LinearMap.range (tateCommRestrict pA φ ψ))] : K :=
  finrankTrace (tateCommRestrict pA φ ψ)

theorem tateComm_eq_of_commute {pA φ ψ : V →ₗ[K] V}
    (hcomm : φ ∘ₗ ψ = ψ ∘ₗ φ) (a : V) :
    tateComm pA φ ψ a
      = pA (ψ (φ a - pA (φ a))) - pA (φ (ψ a - pA (ψ a))) := by
  have mixed : ψ (φ a) = φ (ψ a) := LinearMap.congr_fun hcomm.symm a
  simp only [tateComm_apply, map_sub, mixed]
  abel

end Operators

section Completion

variable {K L : Type*} [Field K] [Field L] [Algebra K L] (u : Place K L)

/-- Projection onto the integral elements of the completion. -/
def tateProj : u.adicCompletion →ₗ[K] u.adicCompletion :=
  (adicIntegersKSubmod u).projection _ (Submodule.exists_isCompl
    (adicIntegersKSubmod u)).choose_spec

theorem tateProj_mem_integers (x : u.adicCompletion) :
    tateProj u x ∈ u.adicCompletionIntegers :=
  Submodule.projection_apply_mem (Submodule.exists_isCompl (adicIntegersKSubmod u)).choose_spec x

theorem tateProj_of_mem {x : u.adicCompletion} (hx : x ∈ u.adicCompletionIntegers) :
    tateProj u x = x :=
  Submodule.projection_apply_of_mem_left
    (Submodule.exists_isCompl (adicIntegersKSubmod u)).choose_spec hx

theorem tateProj_idem : tateProj u ∘ₗ tateProj u = tateProj u :=
  Submodule.isIdempotentElem_projection (Submodule.exists_isCompl
    (adicIntegersKSubmod u)).choose_spec

theorem range_tateProj : LinearMap.range (tateProj u) = adicIntegersKSubmod u :=
  Submodule.range_projection (Submodule.exists_isCompl (adicIntegersKSubmod u)).choose_spec

/-- Multiplication in the completion viewed over the base field. -/
abbrev lmulK (fh : u.adicCompletion) : u.adicCompletion →ₗ[K] u.adicCompletion :=
  Algebra.lmul K u.adicCompletion fh

/-- Tate residue given by the commutator trace. -/
def tateRes (fh gh : u.adicCompletion)
    [FiniteDimensional K (LinearMap.range
      (tateCommRestrict (tateProj u) (lmulK u fh) (lmulK u gh)))] : K :=
  tateCommTrace (tateProj u) (lmulK u fh) (lmulK u gh)

/-- Finiteness condition for images of bounded pole windows. -/
def PoleWindowImageFinite : Prop :=
  ∀ x : u.adicCompletion, Module.Finite K
    (((adicIntegersKSubmod u).map (lmulK u x)).map (adicIntegersKSubmod u).mkQ)

theorem lmul_adicIntegers_subset_poleWindow (fh : u.adicCompletion)
    (πh : u.adicCompletionIntegers) (M : ℕ)
    (hfhM : (πh : u.adicCompletion) ^ M * fh ∈ u.adicCompletionIntegers) :
    Submodule.map (lmulK u fh) (adicIntegersKSubmod u) ≤ poleWindowKSubmod u πh M := by
  apply Submodule.map_le_iff_le_comap.mpr
  intro x hx
  apply (mem_poleWindowKSubmod_iff u πh M (fh * x)).mpr
  exact (mul_assoc ((πh : u.adicCompletion) ^ M) fh x) ▸
    mul_mem hfhM ((mem_adicIntegersKSubmod_iff u x).mp hx)

theorem poleWindowImageFinite [u.FiniteResidue] : PoleWindowImageFinite u := by
  intro x
  obtain ⟨π, irreducible⟩ := IsDiscreteValuationRing.exists_irreducible u.adicCompletionIntegers
  obtain ⟨d, integral⟩ := clearPole u π irreducible x
  have := poleWindowFinite u π irreducible d
  let A := adicIntegersKSubmod u
  have finite := finite_image_modulo A (poleWindowKSubmod u π d) A.mkQ
    (Submodule.ker_mkQ A).ge
  exact Submodule.finiteDimensional_of_le (Submodule.map_mono (f := A.mkQ)
    (lmul_adicIntegers_subset_poleWindow u x π d integral))

end Completion

end ModularCurve.KwF4gRRTate

namespace AlgebraicCurve

section Forms

variable (K E F : Type*) [Field K] [Field E] [Field F]
  [Algebra K E] [Algebra K F] [Algebra E F] [IsScalarTower K E F]

/-- The induced map on Kähler differentials. -/
abbrev kaehlerCotrace : Ω[E⁄K] →ₗ[E] Ω[F⁄K] := KaehlerDifferential.map K K E F

end Forms

section Pullback

variable (K F : Type*) [Field K] [Field F] [Algebra K F]
variable (E : Type*) [Field E] [Algebra K E] [Algebra E F] [IsScalarTower K E F]

/-- Pull a differential back to the extension field. -/
def kaehlerPullback (ωE : Ω[E⁄K]) : Ω[F⁄K] := kaehlerCotrace K E F ωE

end Pullback

/-- Multipliers that make a differential regular at the given place. -/
def Place.regularSubmodule {K F : Type*} [Field K] [Field F] [Algebra K F]
    (w : Place K F) (ωF : Ω[F⁄K]) : Submodule K F :=
  w.integralCoefficients.comap (LinearMap.mulRight K (w.differentialCoeff ωF))

section Values

variable {K E : Type*} [Field K] [Field E] [Algebra K E]

namespace Place

variable (v : Place K E)

/-- Global functions represent every principal part in the completion. -/
def principalPartMap : E →ₗ[K] (v.adicCompletion ⧸ adicIntegersKSubmod v) :=
  (adicIntegersKSubmod v).mkQ.comp (IsScalarTower.toAlgHom K E v.adicCompletion).toLinearMap

theorem principalPartMap_surjective : Function.Surjective v.principalPartMap := by
  intro z
  obtain ⟨y, rfl⟩ := (adicIntegersKSubmod v).mkQ_surjective z
  obtain ⟨x, hx⟩ := exists_sub_mem_adicCompletionIntegers v y
  exact ⟨x, (Submodule.Quotient.eq (adicIntegersKSubmod v)).mpr hx⟩

variable [HasCanonicalLocalResidueKStar K E]

/-- Descend the residue through the kernel of the principal-part map. -/
def residueOnParts : (v.adicCompletion ⧸ adicIntegersKSubmod v) →ₗ[K] v.ResidueField :=
  let zero : LinearMap.ker v.principalPartMap ≤ LinearMap.ker v.localResidue := by
    intro x hx
    have vanishes := LinearMap.mem_ker.mp hx
    change (adicIntegersKSubmod v).mkQ (algebraMap E v.adicCompletion x) = 0 at vanishes
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at vanishes
    exact LinearMap.mem_ker.mpr (v.localResidue_of_mem
      ((algebraMap_mem_adicCompletionIntegers_iff v x).mp vanishes))
  ((LinearMap.ker v.principalPartMap).liftQ v.localResidue zero).comp
    (v.principalPartMap.quotKerEquivOfSurjective v.principalPartMap_surjective).symm.toLinearMap

theorem residueOnParts_apply (x : E) : v.residueOnParts (v.principalPartMap x) =
  v.localResidue x := by
  simp only [residueOnParts, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearMap.quotKerEquivOfSurjective_symm_apply, Submodule.liftQ_apply]

/-- Residue on the completion via principal parts. -/
def completedResidue : v.adicCompletion →ₗ[K] v.ResidueField :=
  v.residueOnParts.comp (adicIntegersKSubmod v).mkQ

end Place

variable [HasCanonicalLocalResidueKStar K E]

/-- Local residue of a completed element in the trace formula. -/
def kwHgfV352_localResidueCompletion (v : Place K E) (xh : v.adicCompletion) : v.ResidueField :=
  v.completedResidue xh

theorem completionResidue_eq_of_sub_mem_integers (v : Place K E) (xh : v.adicCompletion)
    {x : E} (hx : algebraMap E v.adicCompletion x - xh ∈ v.adicCompletionIntegers) :
    kwHgfV352_localResidueCompletion v xh = v.localResidue x := by
  have e : v.principalPartMap x = (adicIntegersKSubmod v).mkQ xh :=
    (Submodule.Quotient.eq (adicIntegersKSubmod v)).mpr hx
  exact (congrArg v.residueOnParts e.symm).trans (v.residueOnParts_apply x)

theorem completionResidue_algebraMap (v : Place K E) (x : E) :
    kwHgfV352_localResidueCompletion v (algebraMap E v.adicCompletion x) = v.localResidue x :=
  v.residueOnParts_apply x

theorem localResidueCompletion_eq_zero_of_mem_integers (v : Place K E)
    {xh : v.adicCompletion} (hxh : xh ∈ v.adicCompletionIntegers) :
    kwHgfV352_localResidueCompletion v xh = 0 := by
  change v.residueOnParts ((adicIntegersKSubmod v).mkQ xh) = 0
  have integral : xh ∈ adicIntegersKSubmod v := hxh
  rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero _).mpr integral, map_zero]

theorem completionResidue_add (v : Place K E) (xh yh : v.adicCompletion) :
    kwHgfV352_localResidueCompletion v (xh + yh) =
      kwHgfV352_localResidueCompletion v xh + kwHgfV352_localResidueCompletion v yh :=
  map_add v.completedResidue xh yh

end Values

section Transport

variable {K : Type*} [Field K] {F : Type*} [Field F] [Algebra K F]
variable {E : Type*} [Field E] [Algebra K E] [Algebra E F] [IsScalarTower K E F]
variable [Algebra.IsIntegral E F] [HasPrincipalDivisors K E] [HasPrincipalDivisors K F]

/-- Local trace transported to the specified base completion. -/
def kwHgfV352_completionTraceAt [FiniteDimensional E F]
    (v : Place K E) (w' : Place K F) (hw' : w' ∈ v.fiber F) (g : F) :
    v.adicCompletion :=
  Eq.ndrec (motive := fun z : Place K E => z.adicCompletion)
    (completionTraceF' E w' g) (Place.mem_fiber.mp hw')

/-- Compare one residue with the trace of a completed coefficient. -/
def completedCotraceAt [FiniteDimensional E F] [HasCanonicalLocalResidueKStar K E]
    [HasCanonicalLocalResidueKStar K F] (ω : Ω[E⁄K]) (v : Place K E)
    (w : Place K F) (hw : w ∈ v.fiber F) (x : F) : Prop :=
  kaehlerResidueTerm (kaehlerPullback K F E ω) (diagonalHom K F x) w =
    Algebra.trace K v.ResidueField (kwHgfV352_localResidueCompletion v
      (kwHgfV352_completionTraceAt v w hw x *
        algebraMap E v.adicCompletion (v.differentialCoeff ω)))

end Transport

section Comparison

variable (K F : Type*) [Field K] [Field F] [Algebra K F]
variable (E : Type*) [Field E] [Algebra K E] [Algebra E F] [IsScalarTower K E F]
variable [HasCanonicalLocalResidueKStar K E] [HasCanonicalLocalResidueKStar K F]
variable [Algebra.IsIntegral E F]

/-- Decomposition of the trace as a sum over the fibre. -/
def KwHgfV352CompletionTraceSum : Prop :=
  ∀ [HasPrincipalDivisors K E] [HasPrincipalDivisors K F] [FiniteDimensional E F]
    (v : Place K E) (x : F), algebraMap E v.adicCompletion (Algebra.trace E F x) =
      ∑ z ∈ (v.fiber F).attach, kwHgfV352_completionTraceAt v z.val z.property x

/-- Local residue identity for integral powers in a fibre. -/
def KwHgfV352R3MPGKPowBasisLocal : Prop :=
  ∀ [HasPrincipalDivisors K E] [HasPrincipalDivisors K F] [∀ w : Place K F, w.FiniteResidue]
    [FiniteDimensional E F] {ω : Ω[E⁄K]}, ω ≠ 0 → kaehlerPullback K F E ω ≠ 0 →
    ∀ (v : Place K E) (w : Place K F) (hw : w ∈ v.fiber F),
      (∀ z ∈ v.fiber F, z.differentialCoeff (kaehlerPullback K F E ω) ∈ z.toValuationSubring) →
      ∀ θ : F, (∀ z ∈ v.fiber F, θ ∈ z.toValuationSubring) →
      ∀ π : F, π ≠ 0 → w.ord π = 1 → (∀ z ∈ v.fiber F, z ≠ w → z.ord π = 0) →
      ∀ j : ℕ, j < Module.finrank K w.ResidueField →
      ∀ k : ℕ, completedCotraceAt ω v w hw (θ ^ j * (π ^ (k + 1))⁻¹)

variable {K F E}

/-- Cotrace identity at a fixed base place for a family of residues. -/
def familyCotraceAt [HasPrincipalDivisors K E] [HasPrincipalDivisors K F]
    (R : ∀ w : Place K F, w.CanonicalLocalResidueDataK)
    (S : ∀ v : Place K E, v.CanonicalLocalResidueDataK)
    (ω : Ω[E⁄K]) (v : Place K E) (x : F) : Prop :=
  (∑ w ∈ v.fiber F, kaehlerResidueTermKFam R (kaehlerPullback K F E ω) (diagonalHom K F x) w) =
    kaehlerResidueTermKFam S ω (diagonalHom K E (Algebra.trace E F x)) v

variable (K F E)

/-- Compatibility of differential pullback with residues over each fibre. -/
def FiberKaehlerCotraceResidueIdentityK : Prop :=
  ∀ [HasPrincipalDivisors K E] [HasPrincipalDivisors K F]
    (R : ∀ w : Place K F, w.CanonicalLocalResidueDataK) {ω : Ω[E⁄K]},
    ω ≠ 0 → kaehlerPullback K F E ω ≠ 0 →
    ∃ S : ∀ v : Place K E, v.CanonicalLocalResidueDataK, ∀ v x, familyCotraceAt R S ω v x

/-- Cotrace identity localized to a possible exceptional place. -/
def CotraceResidueIdentityOnFiberLocalizedK : Prop :=
  ∀ [HasPrincipalDivisors K E] [HasPrincipalDivisors K F]
    (R : ∀ w : Place K F, w.CanonicalLocalResidueDataK) {ω : Ω[E⁄K]},
    ω ≠ 0 → kaehlerPullback K F E ω ≠ 0 →
    ∃ S : ∀ v : Place K E, v.CanonicalLocalResidueDataK, ∀ (v : Place K E) (x : F),
      (∀ a ∈ v.fiber F, ∀ b ∈ v.fiber F,
        x ∉ a.regularSubmodule (kaehlerPullback K F E ω) →
        x ∉ b.regularSubmodule (kaehlerPullback K F E ω) → a = b) → familyCotraceAt R S ω v x

omit [HasCanonicalLocalResidueKStar K E] [HasCanonicalLocalResidueKStar K F] in
theorem FiberKaehlerCotraceResidueIdentityK.localized
    (h : FiberKaehlerCotraceResidueIdentityK K F E) : CotraceResidueIdentityOnFiberLocalizedK K F
      E := by
  intro _ _ R ω nz pull
  obtain ⟨S, yes⟩ := h R nz pull
  exact ⟨S, fun v x _ => yes v x⟩

end Comparison

end AlgebraicCurve

namespace ModularCurve.KwF4gRRTate

variable (K L : Type*) [Field K] [Field L] [Algebra K L]

/-- Finite rank of the commutators defining Tate residues. -/
def KwF4gRRTateCommFinite : Prop :=
  ∀ (u : Place K L) (x y : u.adicCompletion),
    Module.Finite K (LinearMap.range (tateCommRestrict (tateProj u) (lmulK u x) (lmulK u y)))

variable [HasCanonicalLocalResidueKStar K L]

/-- Agreement of Tate residues with local residues. -/
def KwF4gRRTateAgreement (hfin : KwF4gRRTateCommFinite K L) : Prop :=
  ∀ (u : Place K L) [u.FiniteResidue] (x : u.adicCompletion),
    @tateRes K L _ _ _ u x (algebraMap L u.adicCompletion u.uniformizer) (hfin u _ _) =
      Algebra.trace K u.ResidueField (kwHgfV352_localResidueCompletion u x)

variable (F E : Type*) [Field F] [Algebra K F] [Field E] [Algebra K E]
variable [Algebra E F] [IsScalarTower K E F] [Algebra.IsIntegral E F]
variable [HasCanonicalLocalResidueKStar K F] [HasCanonicalLocalResidueKStar K E]

/-- Chain rule for Tate residues. -/
def KwF4gRRTateChainRule (hfinF : KwF4gRRTateCommFinite K F) : Prop :=
  ∀ [HasPrincipalDivisors K E] [HasPrincipalDivisors K F] [FiniteDimensional E F]
    [Nontrivial Ω[E⁄K]] [Nontrivial Ω[F⁄K]] (v : Place K E) [v.DCoordGenerates]
    (w : Place K F) [w.DCoordGenerates], w ∈ v.fiber F → ∀ x : w.adicCompletion,
    @tateRes K F _ _ _ w x (algebraMap F w.adicCompletion (algebraMap E F v.uniformizer))
        (hfinF w _ _) =
      @tateRes K F _ _ _ w
        (x * algebraMap F w.adicCompletion (w.differentialCoeff (kaehlerPullback K F E v.dCoord)))
        (algebraMap F w.adicCompletion w.uniformizer) (hfinF w _ _)

/-- Compatibility of the Tate trace with field trace. -/
def KwF4gRRTateTraceCompat (hfinF : KwF4gRRTateCommFinite K F)
    (hfinE : KwF4gRRTateCommFinite K E) : Prop :=
  ∀ [HasPrincipalDivisors K E] [HasPrincipalDivisors K F] [FiniteDimensional E F]
    (v : Place K E) (w : Place K F) (over : w ∈ v.fiber F) (x : F),
    @tateRes K F _ _ _ w (algebraMap F w.adicCompletion x)
        (algebraMap F w.adicCompletion (algebraMap E F v.uniformizer)) (hfinF w _ _) =
      @tateRes K E _ _ _ v (kwHgfV352_completionTraceAt v w over x)
        (algebraMap E v.adicCompletion v.uniformizer) (hfinE v _ _)

end ModularCurve.KwF4gRRTate

namespace ModularCurve.KwF4R1V391a

variable (K F : Type*) [Field K] [Field F] [Algebra K F]
variable (E : Type*) [Field E] [Algebra K E] [Algebra E F] [IsScalarTower K E F]
variable [Algebra.IsIntegral E F]
variable [HasCanonicalLocalResidueKStar K E] [HasCanonicalLocalResidueKStar K F]

/-- Commutation of completed residue and trace. -/
def KwF4R1V391aResidueTraceCompletionCommute
    [HasPrincipalDivisors K E] [HasPrincipalDivisors K F] : Prop :=
  ∀ [∀ z : Place K F, z.FiniteResidue] [FiniteDimensional E F] [Nontrivial Ω[E⁄K]]
    (v : Place K E) [v.DCoordGenerates] (w : Place K F) [w.DCoordGenerates]
    (over : w ∈ v.fiber F) (x : F),
    kaehlerResidueTerm (kaehlerPullback K F E v.dCoord) (diagonalHom K F x) w =
      Algebra.trace K v.ResidueField
        (kwHgfV352_localResidueCompletion v (kwHgfV352_completionTraceAt v w over x))

end ModularCurve.KwF4R1V391a

end

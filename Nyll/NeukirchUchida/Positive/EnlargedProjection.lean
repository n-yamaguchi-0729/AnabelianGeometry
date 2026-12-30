/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.ConstantGrowth
public import Nyll.NeukirchUchida.Positive.InvariantConstants
public import Nyll.NeukirchUchida.Positive.ProjectionBase
public import Mathlib.FieldTheory.FinTrdeg

/-! # Rational projections with enough invariant translates -/

public section

namespace Nyll.NeukirchUchida.Positive

open IntermediateField Module KummerMap

universe w

private theorem exists_projection_tower (K : Type*) {M N A C : Type*}
    [Field K] [Field M] [Field N] [Field A] [Field C]
    [Algebra K A] [IsAlgClosure K A] [Algebra M A] [Algebra K N]
    {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) K] [Algebra.EssFiniteType (ZMod p) K]
    [Algebra (ZMod p) C] {a : C →+* A}
    [fin : FiniteDimensional K N] [Algebra N A] [tower : IsScalarTower K N A]
    {l : IntermediateField (ZMod p) C} [Algebra l N]
    {s : Set M} {t : Set N} (ht : IsTranscendenceBasis l (Subtype.val : t → N))
    (hi : ∀ y : l, algebraMap N A (algebraMap l N y) = a y)
    (hs : ∀ y ∈ t, ∃ x ∈ s, algebraMap N A y = algebraMap M A x) :
    ∃ (_ : Algebra (ZMod p) N) (_ : Finite t),
      let R := adjoin l t
      ∃ (_ : FiniteDimensional R N) (_ : Algebra.IsAlgebraic R A),
        (∀ c : l, a c ∈ Set.range (algebraMap R A)) ∧
        ∀ g : RingAut A, (∀ z, g (a z) = a z) →
          (∀ x ∈ s, g (algebraMap M A x) = algebraMap M A x) →
          ∀ y, g (algebraMap R A y) = algebraMap R A y := by
  let _ : Algebra (ZMod p) N := Algebra.compHom N (algebraMap (ZMod p) K)
  have : IsScalarTower (ZMod p) K N := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : Algebra.EssFiniteType (ZMod p) N := Algebra.EssFiniteType.comp (ZMod p) K N
  have : IsScalarTower (ZMod p) l N := IsScalarTower.of_algebraMap_eq' (RingHom.ext_zmod _ _)
  have : Algebra.EssFiniteType l N := Algebra.EssFiniteType.of_comp (ZMod p) l N
  have : Algebra.IsAlgebraic N A := Algebra.IsAlgebraic.tower_top (K := K) N
  let R := adjoin l t
  have hf : FiniteDimensional R N := finite_over_basis ht
  obtain ⟨hr, he⟩ := projection_base_properties a (algebraMap l C) s t hi hs
  have hcl : Algebra.IsAlgebraic R A := Algebra.IsAlgebraic.trans R N A
  exact ⟨inferInstance, finite_of_isTranscendenceBasis ht, hf, hcl, hr, he⟩

variable {K L B C : Type*} {A : Type w} [Field K] [Field L] [Field A] [Field B] [Field C]
    [Algebra K A] [Algebra L B] [IsAlgClosure K A] [IsAlgClosure L B]
    {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) K] [Algebra.EssFiniteType (ZMod p) K]
    [IsAlgClosed C] [Algebra (ZMod p) C] [Algebra.IsAlgebraic (ZMod p) C]
    {φ : Gal(A/K) ≃ₜ* Gal(B/L)} {a : C →+* A} {b : C →+* B}
    (h : Horizontal.Aligned φ a b)
    (H : OpenSubgroup Gal(A/perfectClosure K A))
    {M : Type*} [Field M] [Algebra K M] [FiniteDimensional K M]
    [Algebra M A] [IsScalarTower K M A] [Algebra M (fixedField H.toSubgroup)]
    [IsScalarTower M (fixedField H.toSubgroup) A]
    [IsPurelyInseparable M (fixedField H.toSubgroup)]
    {k : Type*} [Field k] [Finite k] [Algebra k M]

local notation "ψ" => onPerfections φ

include h in
/-- Enlarge the opposite level and replace the given projection by one of
no larger degree. Its rational base contains an invariant set of translates
of size greater than twice the new degree. Every geometric automorphism
fixing the original coordinates fixes this entire new base. -/
theorem exists_enlarged_projection {s : Set M}
    (hs : IsTranscendenceBasis k (Subtype.val : s → M)) :
    ∃ (J : OpenSubgroup Gal(A/perfectClosure K A))
      (N : Type w) (_ : Field N) (_ : Algebra K N) (_ : FiniteDimensional K N)
      (_ : Algebra N A) (_ : IsScalarTower K N A)
      (_ : Algebra N (fixedField J.toSubgroup)) (_ : IsScalarTower N (fixedField J.toSubgroup) A)
      (_ : IsPurelyInseparable N (fixedField J.toSubgroup)) (_ : Algebra (ZMod p) N)
      (l : IntermediateField (ZMod p) C) (_ : Finite l) (_ : Algebra l N)
      (t : Set N) (_ : Finite t) (w : Finset C),
      IsTranscendenceBasis l (Subtype.val : t → N) ∧ J ≤ H ∧
      imageFixedField ψ H ≤ imageFixedField ψ J ∧ (∀ c, c ∈ w ↔ c ∈ l) ∧
      (∀ (e : C ≃+* C) (c : C), e c ∈ w ↔ c ∈ w) ∧
      (∀ c ∈ w, b c ∈ imageFixedField ψ J) ∧
      let R := adjoin l t
      ∃ (_ : FiniteDimensional R N) (_ : Algebra.IsAlgebraic R A),
        finrank R N ≤ finrank (adjoin k s) M ∧ 2 * finrank R N < w.card ∧
        (∀ c ∈ w, a c ∈ Set.range (algebraMap R A)) ∧
        ∀ g : RingAut A, (∀ z, g (a z) = a z) →
          (∀ x ∈ s, g (algebraMap M A x) = algebraMap M A x) →
          ∀ y, g (algebraMap R A y) = algebraMap R A y := by
  have := closure_perfection K A
  have hm := exists_large_constant_model (p := p) h H hs Set.finite_empty
    (2 * finrank (adjoin k s) M)
  obtain ⟨l, hl, hn, -, ha⟩ := hm
  obtain ⟨w, hw, hwl, hwe⟩ := exists_invariant_constants l
  let i := a.comp (algebraMap l C)
  let N := adjoin M (Set.range i)
  let J := constantOpen H i
  let t := algebraMap M N '' s
  let _ : Algebra l N := (adjoinedConstantsMap M i).toAlgebra
  have hN : IsScalarTower K N A := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have hfin : FiniteDimensional K N := ha.2.1
  have ht : IsTranscendenceBasis l (Subtype.val : t → N) := ha.2.2.1
  obtain ⟨hd, hJ, -, hD, hb, alg, hNA, hpure⟩ := ha.2.2.2
  obtain ⟨pN, htfin, hf, hcl, hr, he⟩ :=
    exists_projection_tower K (a := a) (s := s) (N := N) (fin := hfin) (tower := hN)
      ht (fun _ ↦ rfl) (by
        rintro _ ⟨x, hx, rfl⟩
        exact ⟨x, hx, (IsScalarTower.algebraMap_apply M N A x).symm⟩)
  refine ⟨J, N, inferInstance, inferInstance, hfin, inferInstance, hN, alg, hNA, hpure,
    pN, l, hl, inferInstance, t, htfin, w, ht, hJ, hD, hwl, hwe,
    fun c hc ↦ hb ⟨c, (hwl _).mp hc⟩, hf, hcl, hd, ?_,
    fun c hc ↦ hr ⟨c, (hwl _).mp hc⟩, he⟩
  rw [hw]
  exact lt_of_le_of_lt (Nat.mul_le_mul_left _ hd) hn

end Nyll.NeukirchUchida.Positive

/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.ConstantLevelModel
public import Nyll.NeukirchUchida.Positive.LargeConstants

/-! # Enlarging constants at a finite model with a uniform degree bound -/

public section

namespace Nyll.NeukirchUchida.Positive

open IntermediateField Module KummerMap

variable {K L A B Ω : Type*} [Field K] [Field L] [Field A] [Field B] [Field Ω]
    [Algebra K A] [Algebra L B] [IsAlgClosure K A] [IsAlgClosure L B]
    {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) K] [Algebra.EssFiniteType (ZMod p) K]
    [IsAlgClosed Ω] [Algebra (ZMod p) Ω] [Algebra.IsAlgebraic (ZMod p) Ω]
    {φ : Gal(A/K) ≃ₜ* Gal(B/L)} {a : Ω →+* A} {b : Ω →+* B}
    (h : Horizontal.Aligned φ a b)
    (H : OpenSubgroup Gal(A/perfectClosure K A))
    {M : Type*} [Field M] [Algebra K M] [FiniteDimensional K M]
    [Algebra M A] [IsScalarTower K M A] [Algebra M (fixedField H.toSubgroup)]
    [IsScalarTower M (fixedField H.toSubgroup) A]
    [IsPurelyInseparable M (fixedField H.toSubgroup)]
    {k : Type*} [Field k] [Finite k] [Algebra k M]

local notation "ψ" => onPerfections φ

include h in
/-- At any open level one may enlarge the constants past a prescribed
threshold, retaining a given basis and an upper bound for the degree.
The geometric subgroup is unchanged and the new opposite field contains
both the previous field and the prescribed constants. -/
theorem exists_large_constant_model {s : Set M}
    (hs : IsTranscendenceBasis k (Subtype.val : s → M)) {t : Set Ω} (ht : t.Finite) (N : ℕ) :
    letI := closure_perfection K A
    ∃ (l : IntermediateField (ZMod p) Ω) (_ : Finite l),
      N < Nat.card l ∧ t ⊆ (l : Set Ω) ∧
      let i := a.comp (algebraMap l Ω)
      let E := adjoin M (Set.range i)
      let H' := constantOpen H i
      letI : Algebra l E := (adjoinedConstantsMap M i).toAlgebra
      letI : Algebra K E := Algebra.compHom E (algebraMap K M)
      IsScalarTower K E A ∧ FiniteDimensional K E ∧
      IsTranscendenceBasis l (Subtype.val : (algebraMap M E '' s) → E) ∧
      finrank (adjoin l (algebraMap M E '' s)) E ≤ finrank (adjoin k s) M ∧
      H' ≤ H ∧ (∀ g : Gal(A/perfectClosure K A),
        (∀ z : Ω, g (a z) = a z) → (g ∈ H' ↔ g ∈ H)) ∧
      imageFixedField ψ H ≤ imageFixedField ψ H' ∧
      (∀ y : l, b y ∈ imageFixedField ψ H') ∧
      ∃ _ : Algebra E (fixedField H'.toSubgroup),
        IsScalarTower E (fixedField H'.toSubgroup) A ∧
        IsPurelyInseparable E (fixedField H'.toSubgroup) := by
  have := closure_perfection K A
  have : CharP K p := charP_of_injective_ringHom (algebraMap (ZMod p) K).injective p
  have : CharP M p := charP_of_injective_ringHom (algebraMap K M).injective p
  let _ : Algebra (ZMod p) M := ZMod.algebra _ _
  have : IsScalarTower (ZMod p) K M := IsScalarTower.of_algebraMap_eq' (RingHom.ext_zmod _ _)
  have : Algebra.EssFiniteType (ZMod p) M := Algebra.EssFiniteType.comp (ZMod p) K M
  have : CharP k p := (algebraMap k M).charP (algebraMap k M).injective p
  let _ : Algebra (ZMod p) k := ZMod.algebra _ _
  have : IsScalarTower (ZMod p) k M := IsScalarTower.of_algebraMap_eq' (RingHom.ext_zmod _ _)
  have : Algebra.EssFiniteType k M := Algebra.EssFiniteType.of_comp (ZMod p) k M
  obtain ⟨l, hl, hn, ht', hc⟩ := exists_large_constants_covering p a
    ((algebraMap M A).comp (algebraMap k M)) ht N
  let i := a.comp (algebraMap l Ω)
  let E := adjoin M (Set.range i)
  have : Algebra.IsAlgebraic M A := Algebra.IsAlgebraic.tower_top (K := K) M
  have : FiniteDimensional M E := finite_adjoined_constants M i
  let _ : Algebra l E := (adjoinedConstantsMap M i).toAlgebra
  let _ : Algebra K E := Algebra.compHom E (algebraMap K M)
  have : IsScalarTower K M E := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have hE : IsScalarTower K E A := IsScalarTower.of_algebraMap_eq fun x ↦
    IsScalarTower.algebraMap_apply K M A x
  obtain ⟨hs', hd⟩ := adjoinedConstants_degree M i p hc hs
  have h' : Horizontal.Aligned ψ a b := fun g ↦ h (g.restrictScalars K)
  obtain ⟨hD, hb⟩ := imageFixedField_constantOpen H h' (algebraMap l Ω)
  exact ⟨l, hl, hn, ht', hE, Module.Finite.trans M E, hs', hd, constantOpen_le H i,
    fun _ hg ↦ constantOpen_geometric H a (algebraMap l Ω) hg, hD, hb,
    constantOpen_model H M i⟩

end Nyll.NeukirchUchida.Positive

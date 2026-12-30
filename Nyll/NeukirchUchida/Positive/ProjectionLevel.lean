/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.EmbeddedLevel
public import Nyll.GaloisCohomology.FieldTheory.FiniteAlgebraicConstants
public import Mathlib.FieldTheory.FinTrdeg

/-! # Projecting at a level containing specified elements -/

public section

namespace Nyll.NeukirchUchida.Positive

open IntermediateField

universe w

variable {K L B : Type*} {A : Type w} [Field K] [Field L] [Field A] [Field B]
    [Algebra K A] [Algebra L B] [IsAlgClosure K A] [IsAlgClosure L B]
    (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) K] [Algebra.EssFiniteType (ZMod p) K]
    (φ : Gal(A/K) ≃ₜ* Gal(B/L))

/-- One open level suffices for a finite family of elements of the opposite
closure. On its source choose a finite model and a rational projection
over the full finite field of constants of that model. -/
theorem exists_projection_level {t : Set B} (ht : t.Finite) :
    ∃ (H : OpenSubgroup Gal(A/perfectClosure K A))
      (M : Type w) (_ : Field M) (_ : Algebra K M) (_ : FiniteDimensional K M)
      (_ : Algebra M A) (_ : IsScalarTower K M A)
      (_ : Algebra M (fixedField H.toSubgroup)) (_ : IsScalarTower M (fixedField H.toSubgroup) A)
      (_ : IsPurelyInseparable M (fixedField H.toSubgroup)) (_ : Algebra (ZMod p) M)
      (k : IntermediateField (ZMod p) M) (_ : Finite k) (s : Set M) (_ : Finite s),
      IsTranscendenceBasis k (Subtype.val : s → M) ∧
      k = algebraicClosure (ZMod p) M ∧ t ⊆ imageFixedField (onPerfections φ) H := by
  have : IsAlgClosed B := IsAlgClosure.isAlgClosed L
  have := closure_perfection L B
  have : Finite t := ht
  let ψ := onPerfections φ
  obtain ⟨J, hJ⟩ := exists_open_fixedField (perfectClosure L B) t
  let H := J.comap ψ.toMulEquiv.toMonoidHom (map_continuous ψ)
  have hH : t ⊆ imageFixedField ψ H :=
    hJ.trans (fixedField_le (Subgroup.map_comap_le _ _))
  obtain ⟨M, m, a, fin, b, hKA, c, hMA, hp, -⟩ :=
    exists_embedded_level_model H Set.finite_empty
  let _ : Algebra (ZMod p) M := Algebra.compHom M (algebraMap (ZMod p) K)
  have : IsScalarTower (ZMod p) K M := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : Algebra.EssFiniteType (ZMod p) M := Algebra.EssFiniteType.comp (ZMod p) K M
  let k := algebraicClosure (ZMod p) M
  have hk : Finite k := FieldTheory.finite_algebraicClosure_of_finite_base (ZMod p) M
  have : Algebra.EssFiniteType k M := Algebra.EssFiniteType.of_comp (ZMod p) k M
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis k M
  exact ⟨H, M, m, a, fin, b, hKA, c, hMA, hp, inferInstance, k, hk, s,
    finite_of_isTranscendenceBasis hs, hs, rfl, hH⟩

end Nyll.NeukirchUchida.Positive

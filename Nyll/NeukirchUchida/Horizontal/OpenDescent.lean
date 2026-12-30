/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Horizontal.LevelIso
public import Nyll.NeukirchUchida.LevelTransport
public import Nyll.NeukirchUchida.Uniqueness

/-! # Descending a realization from a single open subgroup -/

public section

namespace Nyll.NeukirchUchida.Horizontal

open IntermediateField Detection

variable {K L A B : Type*} [Field K] [Field L] [Field A] [Field B]
    [Algebra K A] [Algebra L B] [CharZero K] [Algebra.EssFiniteType ℚ K]
    [IsAlgClosure K A] [IsGalois L B]
    (φ : Gal(A/K) ≃ₜ* Gal(B/L)) (U : OpenSubgroup Gal(A/K)) (e : B ≃+* A)

/-- Translating a realization by any group element preserves the equation
on the intersection of the original open subgroup with its conjugate.
Uniqueness over that finite extension then gives the equation everywhere. -/
theorem realization_of_open
    (he : ∀ (s : Gal(A/fixedField U.toSubgroup)) (x : B),
      levelIso φ U s x = e.symm (s (e x))) :
    ∀ (g : Gal(A/K)) (x : B), φ g x = e.symm (g (e x)) := by
  have h (t : Gal(A/K)) (ht : t ∈ U) (x : B) : e (φ t x) = t (e x) := by
    obtain ⟨s, hs⟩ := (openGroupEquiv U).surjective ⟨t, ht⟩
    have ha := he s x
    rw [levelIso_apply, ← openGroupEquiv_apply U s, hs] at ha
    exact e.eq_symm_apply.mp ha
  intro g x
  obtain ⟨J, hJ, hconj⟩ := exists_common_subgroup U g
  let F := fixedField J.toSubgroup
  have : FiniteDimensional K F := finiteDimensional_fixedField_of_isOpen _ J.isOpen
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have : Algebra.EssFiniteType ℚ F := Algebra.EssFiniteType.comp ℚ K F
  have : IsAlgClosure F A := ⟨IsAlgClosure.isAlgClosed K,
    Algebra.IsAlgebraic.tower_top (K := K) F⟩
  let f := (φ g).symm.toRingEquiv.trans (e.trans g.toRingEquiv)
  have hf (t : Gal(A/K)) (ht : t ∈ J) (y : B) : f (φ t y) = t (f y) := by
    have ha := h _ (hconj t ht) ((φ g).symm y)
    rw [map_mul, map_mul, map_inv, AlgEquiv.mul_apply, AlgEquiv.mul_apply,
      (φ g).apply_symm_apply, AlgEquiv.mul_apply, AlgEquiv.mul_apply] at ha
    change e ((φ g).symm (φ t y)) = g.symm (t (g (e ((φ g).symm y)))) at ha
    exact g.toEquiv.eq_symm_apply.mp ha
  have hfe : f = e := by
    apply realization_unique (levelIso φ J)
    · exact fun s y ↦ f.eq_symm_apply.mpr (hf _ (openGroupEquiv J s).property y)
    exact fun s y ↦ e.eq_symm_apply.mpr (h _ (hJ (openGroupEquiv J s).property) y)
  have ha : g (e ((φ g).symm (φ g x))) = e (φ g x) := DFunLike.congr_fun hfe _
  rw [(φ g).symm_apply_apply] at ha
  exact e.eq_symm_apply.mpr ha.symm

end Nyll.NeukirchUchida.Horizontal

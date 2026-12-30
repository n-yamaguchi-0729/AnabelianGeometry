/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.Rank.IndependentAt
public import Nyll.NeukirchUchida.Horizontal.LineSlices
public import Nyll.AlgebraicCurves.FunctionFields.Extensions.AlgebraicCoordinate
public import Mathlib.Algebra.Algebra.ZMod

/-! # Divisorial slices at arbitrary algebraic constants -/

public section

namespace Nyll.NeukirchUchida.Positive

open Filter IsLocalRing IntermediateField AlgebraicCurve
open Horizontal (GenericFamily line_slices)

variable {A B : Type*} [Field A] [Field B] {p d : ℕ} [Fact p.Prime]

/-- Transport independent residue coordinates under any isomorphism,
without choosing an action on an imperfect coefficient field. -/
theorem IndependentAt.conjugate {U : ValuationSubring A} {x : Fin d → A}
    (hi : IndependentAt p U x) (g : B ≃+* A) :
    IndependentAt p (U.comap g.toRingHom) (g.symm ∘ x) := by
  obtain ⟨hc, s, hs, ht⟩ := hi
  let V := U.comap g.toRingHom
  let f := U.comapHom g.toRingHom
  let e := ResidueField.map f
  have : CharP (ResidueField U) p :=
    charP_of_injective_ringHom (algebraMap (ZMod p) (ResidueField U)).injective p
  have : CharP (ResidueField V) p := e.charP e.injective p
  let _ : Algebra (ZMod p) (ResidueField V) := ZMod.algebra _ _
  let h : ResidueField V →ₐ[ZMod p] ResidueField U :=
    { toRingHom := e, commutes' := DFunLike.congr_fun
        (RingHom.ext_zmod (e.comp (algebraMap (ZMod p) (ResidueField V))) _) }
  have ha (i) : g.symm (x i) ∈ V := by
    change g (g.symm (x i)) ∈ U
    rw [g.apply_symm_apply, ← hs]
    exact (s i).property
  let a (i) : V := ⟨_, ha i⟩
  refine ⟨inferInstance, a, fun _ ↦ rfl, AlgebraicIndependent.of_comp h ?_⟩
  have he (i) : f (a i) = s i := Subtype.ext ((g.apply_symm_apply _).trans (hs i).symm)
  change AlgebraicIndependent (ZMod p) (fun i ↦ residue U (f (a i)))
  simp_rw [he]
  exact ht

/-- Proper places stay proper under pullback through a field isomorphism. -/
theorem conjugate_proper {U : ValuationSubring A} (hu : U ≠ ⊤) (g : B ≃+* A) :
    U.comap g.toRingHom ≠ ⊤ := by
  intro h
  apply hu
  refine top_unique fun x _ ↦ ?_
  obtain ⟨y, rfl⟩ := g.surjective x
  exact show y ∈ U.comap g.toRingHom from h.symm ▸ ValuationSubring.mem_top y

variable [Algebra (ZMod p) A]

/-- Prescribe the residue of one parameter at every algebraic
constant. The same other parameters give independent reductions
on the entire family, and each function is integral cofinitely. -/
theorem divisor_slices (hd : Algebra.trdeg (ZMod p) A = ↑(d + 1))
    {t : A} (ht : Transcendental (ZMod p) t) :
    ∃ (U : algebraicClosure (ZMod p) A → ValuationSubring A) (x : Fin d → A),
      GenericFamily cofinite U ∧ ∀ c, U c ≠ ⊤ ∧ IndependentAt p (U c) x ∧
        t - (c : A) ∈ (U c).nonunits := by
  let C := algebraicClosure (ZMod p) A
  have hd' : Algebra.trdeg C A = ↑(d + 1) := by
    rw [← hd, ← trdeg_add_eq (ZMod p) C, trdeg_eq_zero (R := ZMod p), zero_add]
  have : FinTrdeg C A := finTrdeg_iff_trdeg.mpr (hd'.trans_lt Cardinal.natCast_lt_aleph0)
  obtain ⟨F, _, hF, a, h₁, h₂, he⟩ := exists_algebraic_coordinate (ht.extendScalars C)
  have : FaithfulSMul C F :=
    (faithfulSMul_iff_algebraMap_injective C F).mpr (algebraMap C F).injective
  have hF' : Algebra.trdeg (ZMod p) F = d := by
    rw [← trdeg_add_eq (ZMod p) C, trdeg_eq_zero (R := ZMod p), zero_add]
    exact Cardinal.add_one_inj.mp (hF.trans (hd'.trans (Nat.cast_succ _)))
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis (ZMod p) F
  obtain ⟨e⟩ := Cardinal.mk_eq_nat_iff.mp (hs.cardinalMk_eq_trdeg.trans hF')
  obtain ⟨V, hg, hv⟩ := line_slices F A
  let f := algebraMap C F
  refine ⟨V ∘ f, algebraMap F A ∘ (Subtype.val ∘ e.symm),
    fun y ↦ f.injective.tendsto_cofinite.eventually (hg y), fun c ↦ ?_⟩
  obtain ⟨hn, hm, hx⟩ := hv (f c)
  rw [he] at hx
  exact ⟨hn, independentAt_of_field p _ hm (hs.1.comp e.symm e.symm.injective), hx⟩

end Nyll.NeukirchUchida.Positive

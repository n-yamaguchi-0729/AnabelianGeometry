/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FunctionField.SemilocalFieldEquiv
public import Nyll.AnabelianGeometry.FunctionField.SemilocalPrescribedPole
public import Nyll.AnabelianGeometry.FunctionField.SemilocalMinimalGeneration
public import Nyll.AnabelianGeometry.FunctionField.SemilocalConstantAdditivity
public import Nyll.AnabelianGeometry.FunctionField.MinimalPencilGeneration
public import Nyll.AnabelianGeometry.FunctionField.MinimalPencils
public import Nyll.AlgebraicCurves.FunctionFields.Constants.SemilocalUnits
public import Nyll.AlgebraicCurves.FunctionFields.Transcendence.CurveSeparatingTranscendental
public import Nyll.AlgebraicCurves.FunctionFields.Transcendence.CurveOver
public import Nyll.AlgebraicCurves.Models.Construction.BasicPerfectField
public import Nyll.AlgebraicCurves.Models.Points.InfinitePlace
public import Nyll.AlgebraicCurves.Places.ValuationRings.SemilocalUnits
public import Nyll.AlgebraicCurves.Places.Restriction.EquivComapEqOrdEqDegEq
public import Nyll.AlgebraicCurves.Places.Evaluation.EvalAtMapEqComapEq
public import Nyll.AlgebraicCurves.Places.Evaluation.RationalPlaceValues
public import Nyll.AlgebraicCurves.Places.Evaluation.Evaluation
public import Nyll.AlgebraicCurves.Places.Evaluation.Value
public import Nyll.AlgebraicCurves.Divisors.Principal.PrincipalHom
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
public import Mathlib.Algebra.Field.Subfield.Basic

/-!
# The original place action and every original semilocal unit

The field equivalence already constructed from minimal semilocal units has an
actual place equivalence by the existing place-transport theorem. Prescribed
simple poles identify this place equivalence outside the boundary. Distinct
boundary values identify it on the boundary. Equality of principal divisors
and one nonzero boundary value then identify the field equivalence with the
original comparison on every semilocal unit. No comparison on all original
nonzero field elements is an additional input.
-/

public section

open AlgebraicCurve

namespace AnabelianGeometry.FunctionField

variable {K F K₂ F₂ : Type*} [Field K] [Field F] [Algebra K F]
  [Field K₂] [Field F₂] [Algebra K₂ F₂]

/-- A minimal semilocal unit with distinct values on the whole boundary is
one of the existing separating minimal generators as soon as there are two
boundary points. The nonzero residue values come from the original unit. -/
theorem mem_semilocalMinimalGenerators_of_injective_boundary_values
    [IsCurveOver K F] [IsAlgClosed K]
    (S : Finset (Place K F)) (hS : 1 < S.card)
    (u : semilocalUnits (S : Set (Place K F)))
    (hu : IsMinimal (K := K) (u.val : F))
    (hvalues : Set.InjOn (fun P : Place K F => P.evalAt (u.val : F))
      (S : Set (Place K F))) :
    (u.val : F) ∈ semilocalMinimalGenerators (S : Set (Place K F)) := by
  obtain ⟨P, hP, Q, hQ, hPQ⟩ := Finset.one_lt_card.mp hS
  have hRat (R : Place K F) : R.IsRational :=
    R.isRational_iff_deg_eq_one.mpr (IsCurveOver.deg_eq_one_of_isAlgClosed R)
  have hvalue (R : Place K F) (hR : R ∈ S) :
      R.HasValue (u.val : F) (R.evalAt (u.val : F)) :=
    R.hasValue_evalAt_of_ord_nonneg (hRat R) (u.val : F) u.val.ne_zero
      (by rw [u.property R hR])
  refine ⟨u, rfl, hu, P, hP, Q, hQ, ?_⟩
  exact ⟨Units.mk0 (P.evalAt (u.val : F))
      (P.evalAt_ne_zero (hRat P) u.val.ne_zero (u.property P hP)),
    Units.mk0 (Q.evalAt (u.val : F))
      (Q.evalAt_ne_zero (hRat Q) u.val.ne_zero (u.property Q hQ)),
    hvalue P hP, hvalue Q hQ, fun h => hPQ (hvalues hP hQ h)⟩

/-- At a rational boundary place, forward principal-unit preservation gives
the literal evaluation identity for the common original constant map. -/
theorem evalAt_semilocalUnits_map_of_principalUnits
    (hC : ConstantsAreBase K F) (hC₂ : ConstantsAreBase K₂ F₂)
    (S : Set (Place K F)) (S₂ : Set (Place K₂ F₂))
    (e : semilocalUnits S ≃* semilocalUnits S₂)
    (v : Place K F ≃ Place K₂ F₂)
    (hord : ∀ P u, (v P).ord ((e u).val : F₂) = P.ord (u.val : F))
    (P : Place K F) (hP : P ∈ S) (hRat : P.IsRational)
    (hRat₂ : (v P).IsRational)
    (hunit : ∀ u : semilocalUnits S,
      P.HasValue (u.val : F) 1 → (v P).HasValue ((e u).val : F₂) 1)
    (u : semilocalUnits S) :
    (v P).evalAt ((e u).val : F₂) =
      semilocalConstantWithZeroEquiv hC hC₂ S S₂ e v hord (P.evalAt (u.val : F)) := by
  let a : Kˣ := Units.mk0 (P.evalAt (u.val : F))
    (P.evalAt_ne_zero hRat u.val.ne_zero (u.property P hP))
  have hvalue : P.HasValue (u.val : F) (a : K) :=
    P.hasValue_evalAt_of_ord_nonneg hRat (u.val : F) u.val.ne_zero
      (by rw [u.property P hP])
  have htarget := hasValue_semilocalUnits_map_of_principalUnits hC hC₂ S S₂
    e v hord P hunit u a hvalue
  have horder : (v P).ord ((e u).val : F₂) = 0 :=
    (hord P u).trans (u.property P hP)
  have heval := (v P).hasValue_evalAt_of_ord_nonneg hRat₂ ((e u).val : F₂)
    (e u).val.ne_zero horder.ge
  calc
    (v P).evalAt ((e u).val : F₂) =
        (semilocalConstantEquiv hC hC₂ S S₂ e v hord a : K₂) := heval.unique htarget
    _ = semilocalConstantWithZeroEquiv hC hC₂ S S₂ e v hord (a : K) :=
      (semilocalConstantWithZeroEquiv_apply_unit hC hC₂ S S₂ e v hord a).symm
    _ = semilocalConstantWithZeroEquiv hC hC₂ S S₂ e v hord
        (P.evalAt (u.val : F)) := rfl

section Curves

variable [IsCurveOver K F] [IsCurveOver K₂ F₂] [IsAlgClosed K] [IsAlgClosed K₂]
  [Algebra.EssFiniteType K F] [Algebra.EssFiniteType K₂ F₂]

/-- Agreement on the actual separating minimal units forces the field
equivalence to induce the entire original place correspondence and to agree
with the original comparison on every semilocal unit. Its place equivalence,
principal-divisor comparison, and constant ratio are all proved internally. -/
theorem fieldEquiv_full_compatibility_of_semilocalMinimalValues
    (hC : ConstantsAreBase K F) (hC₂ : ConstantsAreBase K₂ F₂)
    (S : Finset (Place K F)) (S₂ : Finset (Place K₂ F₂))
    (hS : 3 ≤ S.card) (hS₂ : S₂.Nonempty)
    (e : semilocalUnits (S : Set (Place K F)) ≃*
      semilocalUnits (S₂ : Set (Place K₂ F₂)))
    (v : Place K F ≃ Place K₂ F₂)
    (hord : ∀ P u, (v P).ord ((e u).val : F₂) = P.ord (u.val : F))
    (hunit : ∀ P ∈ S, ∀ u : semilocalUnits (S : Set (Place K F)),
      P.HasValue (u.val : F) 1 → (v P).HasValue ((e u).val : F₂) 1)
    (Φ : F ≃+* F₂)
    (hcoeff : ∀ a : K, Φ (algebraMap K F a) =
      algebraMap K₂ F₂ (semilocalConstantRingEquiv hC hC₂ S S₂ hS hS₂ e v hord hunit a))
    (hminimal : ∀ u : semilocalUnits (S : Set (Place K F)),
      (u.val : F) ∈ semilocalMinimalGenerators (S : Set (Place K F)) →
        Φ (u.val : F) = ((e u).val : F₂)) :
    (∀ P, (v P).toValuationSubring = P.toValuationSubring.comap Φ.symm.toRingHom) ∧
    (∀ P f, (v P).ord (Φ f) = P.ord f) ∧
    ∀ u : semilocalUnits (S : Set (Place K F)), Φ (u.val : F) = ((e u).val : F₂) := by
  classical
  let σ := semilocalConstantRingEquiv hC hC₂ S S₂ hS hS₂ e v hord hunit
  have hSnonempty : S.Nonempty := Finset.card_pos.mp (by omega : 0 < S.card)
  have hSone : 1 < S.card := by omega
  have hRat (P : Place K F) : P.IsRational :=
    P.isRational_iff_deg_eq_one.mpr (IsCurveOver.deg_eq_one_of_isAlgClosed P)
  have hRat₂ (Q : Place K₂ F₂) : Q.IsRational :=
    Q.isRational_iff_deg_eq_one.mpr (IsCurveOver.deg_eq_one_of_isAlgClosed Q)
  have hboundary (P : Place K F) (hP : P ∈ S)
      (u : semilocalUnits (S : Set (Place K F))) :
      (v P).evalAt ((e u).val : F₂) = σ (P.evalAt (u.val : F)) :=
    (evalAt_semilocalUnits_map_of_principalUnits hC hC₂
      (S : Set (Place K F)) (S₂ : Set (Place K₂ F₂)) e v hord P hP
      (hRat P) (hRat₂ (v P)) (hunit P hP) u).trans
      (semilocalConstantRingEquiv_apply hC hC₂ S S₂ hS hS₂ e v hord hunit
        (P.evalAt (u.val : F))).symm
  obtain ⟨w, hwmap, hword, -⟩ :=
    Place.exists_equiv_comap_eq_and_ord_eq_and_deg_eq_of_ringEquiv σ Φ hcoeff
  have hwback (P : Place K F) :
      (w P).toValuationSubring.comap Φ.toRingHom = P.toValuationSubring := by
    rw [hwmap P]
    ext f
    change Φ.symm.toRingHom (Φ.toRingHom f) ∈ P.toValuationSubring ↔
      f ∈ P.toValuationSubring
    rw [RingEquiv.symm_toRingHom_apply_toRingHom_apply]
  have heval (P : Place K F) (f : F) (hf : f ∈ P.toValuationSubring) :
      (w P).evalAt (Φ f) = σ (P.evalAt f) := by
    have h := Place.evalAt_map_eq_of_comap_eq σ.toRingHom Φ.toRingHom
      (fun a => hcoeff a) P (w P) (hwback P) (hRat P) hf
    simpa only [RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom] using h
  have hexterior (P : Place K F) (hP : P ∉ S) : w P = v P := by
    let Q := w.symm (v P)
    have hQmap : w Q = v P := w.apply_symm_apply (v P)
    by_contra hne
    have hQP : Q ≠ P := by
      intro h
      apply hne
      exact (congrArg w h.symm).trans hQmap
    obtain ⟨u, hu, hpole, hregular, hseparates⟩ :=
      exists_minimal_semilocalUnit_prescribed_pole S hSnonempty P hP {Q}
        (by simpa only [Finset.mem_singleton] using Ne.symm hQP)
    have huG := mem_semilocalMinimalGenerators_of_injective_boundary_values
      S hSone u hu hseparates
    have hQorder : Q.ord (u.val : F) = -1 := by
      calc
        Q.ord (u.val : F) = (w Q).ord (Φ (u.val : F)) := (hword Q (u.val : F)).symm
        _ = (v P).ord ((e u).val : F₂) := by rw [hQmap, hminimal u huG]
        _ = P.ord (u.val : F) := hord P u
        _ = -1 := hpole
    have hnonneg := hregular Q (Finset.mem_singleton_self Q)
    omega
  obtain ⟨t, ht, hfd, -⟩ := IsCurveOver.exists_separating_transcendental (K := K) (F := F)
  obtain ⟨M⟩ := CurveModel.nonempty_of_perfectField K F ⟨t, ht, hfd⟩
  have : Infinite (Place K F) := CurveModel.infinite_place M
  obtain ⟨R, -, hR⟩ := Set.infinite_univ.exists_notMem_finset S
  obtain ⟨u₀, hu₀, -, -, hseparates₀⟩ :=
    exists_minimal_semilocalUnit_prescribed_pole S hSnonempty R hR ∅
      (Finset.notMem_empty R)
  have hu₀G := mem_semilocalMinimalGenerators_of_injective_boundary_values
    S hSone u₀ hu₀ hseparates₀
  have hw : w = v := by
    apply Equiv.ext
    intro P
    by_cases hP : P ∈ S
    · let Q := w.symm (v P)
      have hQmap : w Q = v P := w.apply_symm_apply (v P)
      have hQ : Q ∈ S := by
        by_contra hQS
        have hQP : Q = P := v.injective ((hexterior Q hQS).symm.trans hQmap)
        exact hQS (by rwa [hQP])
      have hvalues : P.evalAt (u₀.val : F) = Q.evalAt (u₀.val : F) := by
        apply σ.injective
        calc
          σ (P.evalAt (u₀.val : F)) = (v P).evalAt ((e u₀).val : F₂) :=
            (hboundary P hP u₀).symm
          _ = (w Q).evalAt (Φ (u₀.val : F)) := by rw [hQmap, hminimal u₀ hu₀G]
          _ = σ (Q.evalAt (u₀.val : F)) :=
            heval Q (u₀.val : F) (Q.mem_of_ord_nonneg u₀.val.ne_zero
              (by rw [u₀.property Q hQ]))
      exact (congrArg w (hseparates₀ hP hQ hvalues)).trans hQmap
    · exact hexterior P hP
  subst w
  refine ⟨hwmap, hword, ?_⟩
  intro u
  have hΦzero : Φ (u.val : F) ≠ 0 := (map_ne_zero Φ).mpr u.val.ne_zero
  have hdiv : Divisor.divOf (K := K₂) (Φ (u.val : F)) =
      Divisor.divOf (K := K₂) ((e u).val : F₂) := by
    ext Q
    obtain ⟨P, rfl⟩ := v.surjective Q
    rw [Divisor.divOf_apply hΦzero, Divisor.divOf_apply (e u).val.ne_zero,
      hword P (u.val : F), hord P u]
  obtain ⟨c, -, hfactor⟩ := exists_constant_mul_of_divOf_eq hC₂
    hΦzero (e u).val.ne_zero hdiv
  obtain ⟨P, hP⟩ := hSnonempty
  have hmem : (u.val : F) ∈ P.toValuationSubring :=
    P.mem_of_ord_nonneg u.val.ne_zero (by rw [u.property P hP])
  have horder : (v P).ord ((e u).val : F₂) = 0 :=
    (hord P u).trans (u.property P hP)
  have hmem₂ : ((e u).val : F₂) ∈ (v P).toValuationSubring :=
    (v P).mem_of_ord_nonneg (e u).val.ne_zero horder.ge
  have hvaluezero : (v P).evalAt ((e u).val : F₂) ≠ 0 :=
    (v P).evalAt_ne_zero (hRat₂ (v P)) (e u).val.ne_zero horder
  have hscale : c * (v P).evalAt ((e u).val : F₂) = (v P).evalAt ((e u).val : F₂) := by
    calc
      c * (v P).evalAt ((e u).val : F₂) =
          (v P).evalAt (algebraMap K₂ F₂ c * ((e u).val : F₂)) := by
        rw [(v P).evalAt_mul (hRat₂ (v P)) ((v P).algebraMap_mem' c) hmem₂,
          (v P).evalAt_algebraMap c]
      _ = (v P).evalAt (Φ (u.val : F)) := congrArg (v P).evalAt hfactor.symm
      _ = (v P).evalAt ((e u).val : F₂) :=
        (heval P (u.val : F) hmem).trans (hboundary P hP u).symm
  have hc : c = 1 := mul_right_cancel₀ hvaluezero (hscale.trans (one_mul _).symm)
  simpa only [hc, map_one, one_mul] using hfactor

/-- The original semilocal-unit comparison extends uniquely to the original
function fields, inducing exactly the original place correspondence and all
its orders. Constants, the field equivalence, and agreement on every unit
are constructed from the stated semilocal data. -/
theorem existsUnique_fieldEquiv_of_semilocalUnits
    (hC : ConstantsAreBase K F) (hC₂ : ConstantsAreBase K₂ F₂)
    (S : Finset (Place K F)) (S₂ : Finset (Place K₂ F₂))
    (hS : 3 ≤ S.card) (hS₂ : S₂.Nonempty)
    (e : semilocalUnits (S : Set (Place K F)) ≃*
      semilocalUnits (S₂ : Set (Place K₂ F₂)))
    (v : Place K F ≃ Place K₂ F₂)
    (hord : ∀ P u, (v P).ord ((e u).val : F₂) = P.ord (u.val : F))
    (hunit : ∀ P ∈ S, ∀ u : semilocalUnits (S : Set (Place K F)),
      P.HasValue (u.val : F) 1 → (v P).HasValue ((e u).val : F₂) 1) :
    ∃! Φ : F ≃+* F₂,
      (∀ a : K, Φ (algebraMap K F a) =
        algebraMap K₂ F₂ (semilocalConstantRingEquiv hC hC₂ S S₂ hS hS₂ e v hord hunit a)) ∧
      (∀ P, (v P).toValuationSubring = P.toValuationSubring.comap Φ.symm.toRingHom) ∧
      (∀ P f, (v P).ord (Φ f) = P.ord f) ∧
      ∀ u : semilocalUnits (S : Set (Place K F)), Φ (u.val : F) = ((e u).val : F₂) := by
  obtain ⟨Φ, hΦ, -⟩ := existsUnique_fieldEquiv_of_semilocalMinimalValues
    hC hC₂ S S₂ hS hS₂ e v hord hunit
  have hfull := fieldEquiv_full_compatibility_of_semilocalMinimalValues
    hC hC₂ S S₂ hS hS₂ e v hord hunit Φ hΦ.1 hΦ.2.1
  refine ⟨Φ, ⟨hΦ.1, hfull⟩, ?_⟩
  intro Ψ hΨ
  have hconstants : Set.range (algebraMap K F) ⊆
      Ψ.toRingHom.eqLocusField Φ.toRingHom := by
    rintro f ⟨a, rfl⟩
    exact (hΨ.1 a).trans (hΦ.1 a).symm
  have hgenerators : semilocalMinimalGenerators (S : Set (Place K F)) ⊆
      Ψ.toRingHom.eqLocusField Φ.toRingHom := by
    rintro f ⟨u, rfl, -⟩
    exact (hΨ.2.2.2 u).trans (hfull.2.2 u).symm
  have hwhole := IntermediateField.adjoin_le_subfield
    (F := K) (S := semilocalMinimalGenerators (S : Set (Place K F))) hconstants hgenerators
  rw [adjoin_semilocalMinimalGenerators_eq_top S (by omega),
    IntermediateField.top_toSubfield] at hwhole
  apply RingEquiv.ext
  intro f
  exact hwhole (Subfield.mem_top f)

end Curves

end AnabelianGeometry.FunctionField

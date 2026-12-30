/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JacobianVarieties.Generalized.TwoPoints
public import Nyll.AlgebraicCurves.Places.Evaluation.Value
public import Nyll.AlgebraicCurves.FunctionFields.Constants.ConstantsAreBaseDegEqOne

/-! # Boundary coordinates of a reduced modulus -/

@[expose] public section

noncomputable section

namespace AlgebraicCurve.Modulus

open IsLocalRing

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

private theorem scalarReduction_of_value (v : Place K F) (n : ℕ) (hn : n = 1)
    (x : v.toValuationSubringˣ) (a : Kˣ)
    (h : v.HasValue ((x : v.toValuationSubring) : F) (a : K)) :
    Units.map (algebraMap K (v.toValuationSubring ⧸ (maximalIdeal v.toValuationSubring) ^ n)) a =
      LubinTate.Valuations.unitReduction ((maximalIdeal v.toValuationSubring) ^ n) x := by
  rw [hn, pow_one]
  apply Units.ext
  exact h.residue_eq.symm

variable [IsAlgClosed K] [IsCurveOver K F]
  (m : Modulus K F) (hm : ∀ v, m v ≠ 0 → m v = 1)

/-- Write the local units as a product over the finite support. -/
def supportJetUnits : (↥m.support → Kˣ) ≃* m.LocalJetUnits :=
  (MulEquiv.arrowCongr (Equiv.subtypeEquivRight fun _ => Finsupp.mem_support_iff)
    (MulEquiv.refl Kˣ)).trans
    (MulEquiv.piCongrRight fun v : {v : Place K F // m v ≠ 0} =>
      v.val.reducedJetScalarEquiv (m v.val) (hm v.val v.property)
        (v.val.isRational_iff_deg_eq_one.mpr (IsCurveOver.deg_eq_one_of_isAlgClosed v.val)))

/-- The residue tuple of a function that is a unit along the boundary. -/
theorem supportJetUnits_of_values (z : ↥m.support → Kˣ) (f : m.awayUnits)
    (hz : ∀ i : ↥m.support, i.val.HasValue (f.val : F) (z i : K)) :
    m.supportJetUnits hm z = m.jetMap f := by
  funext v
  let i : ↥m.support := ⟨v.val, Finsupp.mem_support_iff.mpr v.property⟩
  have hr := v.val.isRational_iff_deg_eq_one.mpr (IsCurveOver.deg_eq_one_of_isAlgClosed v.val)
  change v.val.reducedJetScalarEquiv (m v.val) (hm v.val v.property) hr (z i) =
    LubinTate.Valuations.unitReduction _ (m.localUnit f v.val v.property)
  rw [Place.reducedJetScalarEquiv_apply]
  refine scalarReduction_of_value v.val _ (hm v.val v.property) (m.localUnit f v.val v.property)
    (z i) ?_
  rw [localUnit_coe]
  exact hz i

/-- Quotient of boundary units by the diagonal scalar subgroup. -/
def torusProjection : (↥m.support → Kˣ) →* Multiplicative m.toPic0.ker :=
  m.jetBoundaryToKernel.comp (m.supportJetUnits hm).toMonoidHom

/-- All elements of the Picard kernel are represented by tuples. -/
theorem torusProjection_surjective : Function.Surjective (m.torusProjection hm) :=
  m.jetBoundaryToKernel_surjective.comp (m.supportJetUnits hm).surjective

/-- A tuple maps to the identity precisely when it is constant. -/
theorem torusProjection_eq_one (b : Place K F) (z : ↥m.support → Kˣ) :
    m.torusProjection hm z = 1 ↔ ∃ c : Kˣ, ∀ i, z i = c := by
  have hc := constantsAreBase_of_deg_eq_one b (IsCurveOver.deg_eq_one_of_isAlgClosed b)
  have hs (c : Kˣ) : m.supportJetUnits hm (fun _ => c) = m.scalarJets c :=
    m.supportJetUnits_of_values hm _ (m.scalarAway c) fun i =>
      i.val.hasValue_algebraMap (c : K)
  change m.jetBoundaryToKernel (m.supportJetUnits hm z) = 1 ↔ _
  rw [← MonoidHom.mem_ker, ker_jetBoundaryToKernel _ hc]
  constructor
  · rintro ⟨c, h⟩
    exact ⟨c, congrFun ((m.supportJetUnits hm).injective (h.symm.trans (hs c).symm))⟩
  · rintro ⟨c, h⟩
    exact ⟨c, (hs c).symm.trans (congrArg (m.supportJetUnits hm) (funext h).symm)⟩

end AlgebraicCurve.Modulus

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Places.ValuationRings.SemilocalUnits
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.PencilMatchingOrders
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.PencilOpposite

/-! # Normalizing functions with prescribed orders at one marked point -/

public section

namespace AlgebraicCurve.Modulus

open Divisor

variable {K F G : Type*} [Field K] [IsAlgClosed K] [Field F] [Algebra K F]
  [IsCurveOver K F] {S : Set (Place K F)} {P : Place K F}

/-- A semilocal unit has a nonzero value at each marked point. -/
theorem exists_semilocal_value (hp : P ∈ S) (f : semilocalUnits S) :
    ∃ a : K, P.HasValue (f.val : F) a ∧ a ≠ 0 := by
  have hr := P.isRational_iff_deg_eq_one.mpr (IsCurveOver.deg_eq_one_of_isAlgClosed P)
  have h := f.property P hp
  obtain ⟨a, ha, hu⟩ := P.exists_hasValue_of_surjective hr
    (P.mem_of_ord_nonneg f.val.ne_zero h.ge)
  exact ⟨a, ha, hu (P.isUnit_mk_of_ord_eq_zero f.val.ne_zero h)⟩

/-- Orders everywhere and one nonzero residue determine a semilocal unit. -/
theorem semilocal_eq_of_normalization {f g : semilocalUnits S} {a : K} (ha : a ≠ 0)
    (hf : P.HasValue (f.val : F) a) (hg : P.HasValue (g.val : F) a)
    (h : ∀ v : Place K F, v.ord (f.val : F) = v.ord (g.val : F)) : f = g := by
  obtain ⟨c, -, hc⟩ := proportional_of_same_orders P f.val.ne_zero g.val.ne_zero h
  have he := ((P.hasValue_algebraMap c).mul hg).unique (hc ▸ hf)
  have h₁ : c = 1 := mul_right_cancel₀ ha (he.trans (one_mul a).symm)
  rw [h₁, map_one, one_mul] at hc
  exact Subtype.ext (Units.ext hc)

variable [Field G] [Algebra K G] [IsCurveOver K G] {T : Set (Place K G)}
  {e : Place K F ≃ Place K G}

/-- A principal divisor correspondence transports semilocal units after
prescribing the residue at one marked point. -/
theorem exists_normalized_semilocal_map
    (hpr : ∀ B : Divisor K F, IsPrincipal (Finsupp.domCongr e B) ↔ B.IsPrincipal)
    (hs : ∀ v, e v ∈ T ↔ v ∈ S) (hp : P ∈ S) (ρ : K ≃* K) :
    ∃ φ : semilocalUnits S → semilocalUnits T,
      (∀ v f, (e v).ord ((φ f).val : G) = v.ord (f.val : F)) ∧
      ∀ f a, P.HasValue (f.val : F) a → (e P).HasValue ((φ f).val : G) (ρ a) := by
  have hm (f : semilocalUnits S) : ∃ g : semilocalUnits T,
      (∀ v, (e v).ord (g.val : G) = v.ord (f.val : F)) ∧
      ∀ b, P.HasValue (f.val : F) b → (e P).HasValue (g.val : G) (ρ b) := by
    obtain ⟨a, ha, hn⟩ := exists_semilocal_value hp f
    obtain ⟨y, hy, ho⟩ := DoublePencil.exists_matching_orders hpr f.val.ne_zero
    obtain ⟨z, hz, he⟩ := DoublePencil.exists_normalize_at_unit
      ((ho P).trans (f.property P hp)) hy
    have hc := (e P).hasValue_algebraMap (ρ a)
    have hnc := hc.ne_zero ((map_ne_zero ρ).mpr hn)
    have hnz := hz.ne_zero one_ne_zero
    let g := Units.mk0 (algebraMap K G (ρ a) * z) (mul_ne_zero hnc hnz)
    have hg (v) : (e v).ord (g : G) = v.ord (f.val : F) := by
      rw [show (g : G) = _ * z from rfl, Place.ord_mul _ hnc hnz,
        Place.ord_algebraMap, zero_add, he, ho]
    have ht : g ∈ semilocalUnits T := by
      intro w hw
      obtain ⟨v, rfl⟩ := e.surjective w
      exact (hg v).trans (f.property v ((hs v).mp hw))
    refine ⟨⟨g, ht⟩, hg, fun b hb => ?_⟩
    rw [hb.unique ha, show (g : G) = _ * z from rfl]
    simpa only [mul_one] using hc.mul hz
  choose φ ho hv using hm
  exact ⟨φ, fun v f => ho f v, hv⟩

end AlgebraicCurve.Modulus

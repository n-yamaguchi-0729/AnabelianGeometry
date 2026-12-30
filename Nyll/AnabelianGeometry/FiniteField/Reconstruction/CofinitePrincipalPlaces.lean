/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Order.Filter.Cofinite
public import Nyll.AlgebraicCurves.Places.Orders.PrescribedOrders
public import Nyll.AlgebraicCurves.Places.Restriction.EquivComapEqOrdEqDegEq
public import Nyll.JacobianVarieties.Picard.AbelJacobi.PositiveGenusPointSeparation

/-! # Recovering the exceptional places of a cofinite principal-divisor comparison -/

public section

universe u

open Filter

namespace AlgebraicCurve.Divisor

variable {K F G : Type u} [Field K] [Field F] [Field G] [Algebra K F] [Algebra K G]

/-- An order-compatible field isomorphism preserves and reflects principal divisors. -/
theorem isPrincipal_domCongr_iff_of_orders (e : Place K F ≃ Place K G)
    (τ : F ≃+* G) (ho : ∀ P z, (e P).ord (τ z) = P.ord z) (D : Divisor K F) :
    IsPrincipal (Finsupp.domCongr e D) ↔ D.IsPrincipal := by
  constructor
  · rintro ⟨w, hw, h⟩
    obtain ⟨z, rfl⟩ := τ.surjective w
    refine ⟨z, (map_ne_zero_iff τ τ.injective).mp hw, fun P => ?_⟩
    have he : D (e.symm (e P)) = (e P).ord (τ z) := h (e P)
    rwa [e.symm_apply_apply, ho] at he
  · rintro ⟨z, hz, h⟩
    refine ⟨τ z, (map_ne_zero_iff τ τ.injective).mpr hz, ?_⟩
    intro Q
    obtain ⟨P, rfl⟩ := e.surjective Q
    change D (e.symm (e P)) = (e P).ord (τ z)
    rw [e.symm_apply_apply, ho, h]

variable [IsAlgClosed K] [HasPrincipalDivisors K F] [IsCurveOver K G]
  [Algebra.EssFiniteType K G]

/-- By weak approximation one can prescribe a single exceptional coefficient
and set all other exceptional coefficients to zero. Positive genus then
identifies the corresponding two points. -/
theorem eq_of_cofinite_principal_places (hg : 0 < genusFF K G)
    (e v : Place K F ≃ Place K G)
    (he : ∀ D : Divisor K F, IsPrincipal (Finsupp.domCongr e D) ↔ D.IsPrincipal)
    (hv : ∀ D : Divisor K F, IsPrincipal (Finsupp.domCongr v D) ↔ D.IsPrincipal)
    (hc : ∀ᶠ P in cofinite, e P = v P) : e = v := by
  classical
  have hs := eventually_cofinite.mp hc
  apply Equiv.ext
  intro P
  obtain ⟨x, hx, h⟩ := Place.exists_forall_ord_eq hs.toFinset (Finsupp.single P 1)
  obtain ⟨D, hd, -⟩ := HasPrincipalDivisors.exists_divisor (K := K) x hx
  have hD : D.IsPrincipal := ⟨x, hx, hd⟩
  let E := D - Finsupp.single P 1
  have heq : Finsupp.domCongr e E = Finsupp.domCongr v E := by
    simp only [Finsupp.domCongr_apply, Finsupp.equivMapDomain_eq_mapDomain]
    refine Finsupp.mapDomain_congr rfl fun Q hQ => ?_
    by_contra hne
    have hm : Q ∈ hs.toFinset := hs.mem_toFinset.mpr hne
    apply (Finsupp.mem_support_iff.mp hQ)
    exact sub_eq_zero.mpr ((hd Q).trans (h Q hm))
  have hdiff : Finsupp.domCongr e D - Finsupp.domCongr v D =
      Finsupp.single (e P) 1 - Finsupp.single (v P) 1 := by
    dsimp only [E] at heq
    simp only [map_sub, Finsupp.domCongr_apply, Finsupp.equivMapDomain_single] at heq
    exact sub_eq_sub_iff_sub_eq_sub.mp heq
  apply eq_of_single_sub_single_principal_of_genus_pos hg
  rw [← hdiff]
  exact mem_principal.mp (principal.sub_mem (mem_principal.mpr ((he D).mpr hD))
    (mem_principal.mpr ((hv D).mpr hD)))

/-- A semilinear field comparison agreeing with a positive-genus principal
correspondence away from a finite set agrees at all places. -/
theorem orders_of_cofinite_principal_places (hg : 0 < genusFF K G)
    (e : Place K F ≃ Place K G)
    (he : ∀ D : Divisor K F, IsPrincipal (Finsupp.domCongr e D) ↔ D.IsPrincipal)
    (σ : K ≃+* K) (τ : F ≃+* G)
    (ht : ∀ a : K, τ (algebraMap K F a) = algebraMap K G (σ a))
    (hc : ∀ᶠ P in cofinite, ∀ z, (e P).ord (τ z) = P.ord z) :
    ∀ P z, (e P).ord (τ z) = P.ord z := by
  obtain ⟨v, -, hv, -⟩ :=
    Place.exists_equiv_comap_eq_and_ord_eq_and_deg_eq_of_ringEquiv σ τ ht
  have h : ∀ᶠ P in cofinite, e P = v P := by
    filter_upwards [hc] with P hP
    apply Place.ext
    refine SetLike.ext fun w => ?_
    obtain ⟨z, rfl⟩ := τ.surjective w
    rw [Place.integral_iff_order, Place.integral_iff_order, hv, hP]
  rw [eq_of_cofinite_principal_places hg e v he (isPrincipal_domCongr_iff_of_orders v τ hv) h]
  exact hv

end AlgebraicCurve.Divisor

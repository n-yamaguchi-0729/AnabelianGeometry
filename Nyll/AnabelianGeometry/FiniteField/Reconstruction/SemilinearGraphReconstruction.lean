/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Models.Construction.BasicPerfectField
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelCanonicalSystems
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.CofinitePrincipalPlaces
public import Nyll.AnabelianGeometry.FunctionField.GraphSeparatingCoordinate
public import Nyll.AnabelianGeometry.FunctionField.SemilinearGraphComposition

/-! # Semilinear reconstruction from one separating pencil and graph persistence -/

public section

universe u

open AlgebraicCurve AlgebraicCurve.Divisor IntermediateField

namespace AnabelianGeometry.FunctionField

variable {K F G : Type u} [Field K] [IsAlgClosed K]
  [Field F] [Algebra K F] [HasPrincipalDivisors K F]
  [Field G] [Algebra K G] [IsCurveOver K G] [Algebra.EssFiniteType K G]

/-- A single matched separating coordinate recovers the semilinear field
isomorphism and all normalized orders. The graph criterion is applied over
the common field of constants after a change of target coordinates. -/
theorem exists_ringEquiv_of_graphPersistence (e : Place K F ≃ Place K G)
    (he : ∀ D : Divisor K F, IsPrincipal (Finsupp.domCongr e D) ↔ D.IsPrincipal)
    (hg : 2 ≤ genusFF K G)
    (hgraph : ∀ (H : Type u) [Field H] [Algebra K H] [IsCurveOver K H]
      [Algebra.EssFiniteType K H] (v : Place K F ≃ Place K H), 2 ≤ genusFF K H →
      (∀ D : Divisor K F, IsPrincipal (Finsupp.domCongr v D) ↔ D.IsPrincipal) →
      CoveredByCorrespondences v → GraphPersistence v)
    (σ : K ≃+* K) {x : F} {y : G}
    (hx : Transcendental K x) (hxf : FiniteDimensional K⟮x⟯ F)
    (hxs : Algebra.IsSeparable K⟮x⟯ F)
    (hy : Transcendental K y) (hyf : FiniteDimensional K⟮y⟯ G)
    (hys : Algebra.IsSeparable K⟮y⟯ G)
    (hv : CofiniteValueCorrespondence σ.toRingHom e x y) :
    ∃ ψ : F ≃+* G, (∀ a, ψ (algebraMap K F a) = algebraMap K G (σ a)) ∧
      ψ x = y ∧ ∀ P z, (e P).ord (ψ z) = P.ord z := by
  obtain ⟨H, fH, aH, cH, dH, τ, v, ht, ho, hz, hzf, hzs⟩ :=
    exists_twisted_coordinate σ hy hyf hys
  have hpr := isPrincipal_domCongr_iff_of_orders v τ ho
  have hw (D : Divisor K F) :
      IsPrincipal (Finsupp.domCongr (e.trans v) D) ↔ D.IsPrincipal := by
    rw [← Finsupp.domCongr_trans, AddEquiv.trans_apply, hpr, he]
  obtain ⟨M⟩ := CurveModel.nonempty_of_perfectField K G ⟨y, hy, hyf⟩
  obtain ⟨p⟩ := M.nonempty_place
  have hg' : 2 ≤ genusFF K H := hg.trans (genusFF_eq_of_principal v hpr p).le
  have hc := cofiniteValueCorrespondence_twist σ e τ v ht ho hv
  obtain ⟨u, hxy, hu⟩ := exists_algEquiv_of_graphPersistence (e.trans v)
    (hgraph H (e.trans v) hg' hw) hx hxf hxs hz hzf hzs hc
  obtain ⟨ψ, hψ, hψx, hord⟩ :=
    exists_semilinear_of_twisted_graph σ e τ v ht ho u hxy hu
  exact ⟨ψ, hψ, hψx, orders_of_cofinite_principal_places (by omega) e he σ ψ hψ hord⟩

end AnabelianGeometry.FunctionField

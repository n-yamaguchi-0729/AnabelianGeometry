/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelBoundaryField
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelTorusIndex

/-! # A pointed Abel correspondence with at least three punctures -/

public section

universe u

namespace AlgebraicCurve.Modulus

open Divisor

variable {K F G : Type u} [Field K] [IsAlgClosed K]
  [Field F] [Algebra K F] [IsCurveOver K F] [Algebra.EssFiniteType K F]
  [Field G] [Algebra K G] [IsCurveOver K G] [Algebra.EssFiniteType K G]

/-- For genus zero and one with at least three boundary points the
generalized Abel classes determine the field and all the open places. -/
theorem exists_semilinear_of_low_genus_abel
    (hg : genusFF K F ≤ 1) (e : Place K F ≃ Place K G)
    (hpr : ∀ B : Divisor K F, IsPrincipal (Finsupp.domCongr e B) ↔ B.IsPrincipal)
    (m : Modulus K F) (n : Modulus K G) (hr : 3 ≤ m.support.card)
    (hm : ∀ v, m v ≠ 0 → m v = 1) (hn : ∀ v, n v ≠ 0 → n v = 1)
    (hs : ∀ v, e v ∈ n.support ↔ v ∈ m.support)
    (φ : m.ClassGroupZero ≃+ n.ClassGroupZero)
    (hk : ∀ z, n.toPic0 (φ z) = 0 ↔ m.toPic0 z = 0)
    (u : Place K F) (hu : m u = 0) (hu' : n (e u) = 0)
    (du : u.deg = 1) (du' : (e u).deg = 1)
    (he : ∀ v, m v = 0 → φ (m.classAbel u hu du v) = n.classAbel (e u) hu' du' (e v)) :
    ∃ (e' : Place K F ≃ Place K G) (σ : K ≃+* K) (ψ : F ≃+* G),
      (∀ v, v ∉ m.support → e' v = e v) ∧
      (∀ a, ψ (algebraMap K F a) = algebraMap K G (σ a)) ∧
      ∀ v f, (e' v).ord (ψ f) = v.ord f := by
  have hs' (v) : n (e v) = 0 ↔ m v = 0 := by
    simpa only [Finsupp.mem_support_iff, not_not] using (hs v).not
  let α := m.support.equivFin.symm
  let β : Fin m.support.card ≃ ↥n.support := α.trans (e.subtypeEquiv fun v => (hs v).symm)
  obtain ⟨χ, -, ht⟩ := boundaryTransport_of_classAbel m n hm hn e hs' φ hk u hu hu' du du' he
  let q := χ.toMonoidHom.comp (m.torusProjection hm)
  have hq (z) : q z = 1 ↔ ∃ c : Kˣ, ∀ i, z i = c := by
    change χ (m.torusProjection hm z) = 1 ↔ _
    rw [← map_one χ, χ.injective.eq_iff, m.torusProjection_eq_one hm u]
  exact (BoundaryTransport.reindex α ht β).exists_semilinear hpr hs
    (fun _ => rfl) hg hr (indexedTorus_eq_one α q hq)
    (indexedTorus_eq_one β _ (n.torusProjection_eq_one hn (e u)))
    (indexedTorus_surjective α q (χ.surjective.comp (m.torusProjection_surjective hm)))
    (indexedTorus_surjective β _ (n.torusProjection_surjective hn))

end AlgebraicCurve.Modulus

/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Local.Naturality

/-! # Equivariance of filtered local reciprocity -/

public section

namespace Nyll.NeukirchUchida.Local

open LocalFieldTheory LocalFieldTheory.IsNonarchimedeanLocalField
open scoped ValuativeRel

variable {K L : Type*} [Field K] [Field L]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]

open ProCGroups.Abelian

variable {φ : Gal(SeparableClosure K/K) ≃ₜ* Gal(SeparableClosure L/L)}
    {α : Gal(SeparableClosure K/K) ≃ₜ* Gal(SeparableClosure K/K)}
    {β : Gal(SeparableClosure L/L) ≃ₜ* Gal(SeparableClosure L/L)}

private theorem congr_square {G H : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    (r : G ≃ₜ* H) (s : G ≃ₜ* G) (t : H ≃ₜ* H)
    (hc : ∀ g, r (s g) = t (r g)) (x : TopologicalAbelianization G) :
    TopologicalAbelianization.congr r (TopologicalAbelianization.congr s x) =
      TopologicalAbelianization.congr t (TopologicalAbelianization.congr r x) := by
  obtain ⟨g, rfl⟩ := TopologicalAbelianization.surjective_mk G x
  simp only [TopologicalAbelianization.congr_apply_mk, hc]

/-- The map on units carries a commuting square of filtered group maps
to the corresponding commuting square under local reciprocity. -/
theorem PreservesUpper.unitEquiv_square (h : PreservesUpper φ)
    (ha : PreservesUpper α) (hb : PreservesUpper β)
    (hc : ∀ g, φ (α g) = β (φ g)) (x : 𝒪[K]ˣ) :
    h.unitEquiv (ha.unitEquiv x) = hb.unitEquiv (h.unitEquiv x) := by
  apply unitArtin_injective L
  rw [h.unitEquiv_artin, hb.unitEquiv_artin, ha.unitEquiv_artin, h.unitEquiv_artin]
  exact congr_square φ α β hc (unitArtin K x)

/-- Conjugation by lifts acts on the recovered units through the induced
automorphisms of the two base fields. -/
theorem PreservesUpper.unitEquiv_conjugation (h : PreservesUpper φ)
    (a : K ≃+* K) (b : L ≃+* L)
    (e : SeparableClosure K ≃+* SeparableClosure K)
    (f : SeparableClosure L ≃+* SeparableClosure L)
    (he : ∀ x, e (algebraMap K (SeparableClosure K) x) =
      algebraMap K (SeparableClosure K) (a x))
    (hf : ∀ x, f (algebraMap L (SeparableClosure L) x) =
      algebraMap L (SeparableClosure L) (b x))
    (hc : ∀ g, φ (conjugation a e he g) = conjugation b f hf (φ g))
    (x y : 𝒪[K]ˣ) (hy : ((y : 𝒪[K]) : K) = a.symm x) :
    ((h.unitEquiv y : 𝒪[L]) : L) = b.symm (h.unitEquiv x) := by
  have ha := preservesUpper_of_realization e (conjugation_apply a e he)
  have hb := preservesUpper_of_realization f (conjugation_apply b f hf)
  have hy' : y = ha.unitEquiv x := by
    apply Units.ext
    exact Subtype.ext (hy.trans (ha.unitEquiv_eq a e he (conjugation_apply a e he) x).symm)
  rw [hy', h.unitEquiv_square ha hb hc]
  exact hb.unitEquiv_eq b f hf (conjugation_apply b f hf) _

end Nyll.NeukirchUchida.Local

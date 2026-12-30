/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Local.Absolute
public import Nyll.NeukirchUchida.SeparableLift
public import Nyll.NeukirchUchida.Local.Centralizer

/-! # Local isomorphisms and filtered outer isomorphisms -/

@[expose] public section

noncomputable section

namespace Nyll.NeukirchUchida.Local

open RamificationTheory.LocalField GaloisLevel

variable {K L : Type*} [Field K] [Field L]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]

local notation "S" => SeparableClosure K
local notation "T" => SeparableClosure L
local notation "U" => separableLocalUpperRamificationGroup

variable {φ : Gal(SeparableClosure K/K) ≃ₜ* Gal(SeparableClosure L/L)}

/-- Ramification preservation depends only on the outer class. -/
theorem PreservesUpper.congr {ψ : Gal(S/K) ≃ₜ* Gal(T/L)} (h : PreservesUpper φ)
    (heq : Quotient.mk (outerSetoid _ _) φ = Quotient.mk _ ψ) : PreservesUpper ψ := by
  obtain ⟨a, ha⟩ := Quotient.exact heq
  have hc : PreservesUpper (φ.symm.trans ψ) := by
    apply preservesUpper_of_realization a.symm.toRingEquiv
    intro g x
    change ψ (φ.symm g) x = a (g (a.symm x))
    have hx : a (φ (φ.symm g) (a.symm x)) = ψ (φ.symm g) (a (a.symm x)) :=
      DFunLike.congr_fun (ha (φ.symm g)) (a.symm x)
    rw [φ.apply_symm_apply, a.apply_symm_apply] at hx
    exact hx.symm
  intro t g
  have he : φ g ∈ U L t ↔ ψ (φ.symm (φ g)) ∈ U L t := hc t (φ g)
  rw [φ.symm_apply_apply] at he
  exact (h t g).trans he

/-- The filtration condition as a predicate on outer classes. -/
def Filtered : Quotient (outerSetoid Gal(S/K) Gal(T/L)) → Prop :=
  Quotient.lift PreservesUpper fun _ _ h ↦ propext
    ⟨fun hφ ↦ hφ.congr (Quotient.sound h), fun hψ ↦ hψ.congr (Quotient.sound h).symm⟩

/-- Evaluate the quotient predicate on a representative. -/
theorem filtered_mk_iff : Filtered (Quotient.mk (outerSetoid _ _) φ) ↔ PreservesUpper φ :=
  Iff.rfl

/-- Local outer isomorphisms that preserve upper ramification. -/
abbrev FilteredOuter (K L : Type*) [Field K] [Field L]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L] :=
  {c : Quotient (outerSetoid Gal(SeparableClosure K/K) Gal(SeparableClosure L/L)) // Filtered c}

/-- The contravariant outer isomorphism induced by a local field isomorphism. -/
def outerMap (τ : L ≃+* K) : FilteredOuter K L := by
  refine ⟨Separable.toOuter S T τ, ?_⟩
  obtain ⟨e, he⟩ := Separable.exists_lift S T τ
  rw [Separable.toOuter_eq τ e he, filtered_mk_iff]
  exact preservesUpper_of_realization e (fun _ _ ↦ rfl)

/-- The field isomorphism is recovered uniquely from its outer class.
This gives the injective half of the local correspondence in both
characteristics. -/
theorem outerMap_injective : Function.Injective (outerMap (K := K) (L := L)) := by
  intro τ υ h
  obtain ⟨e, he⟩ := Separable.exists_lift S T τ
  have hh : Separable.toOuter S T υ = Separable.toOuter S T τ := congrArg Subtype.val h.symm
  rw [Separable.toOuter_eq τ e he, Separable.toOuter_eq_iff] at hh
  obtain ⟨f, hf, hφ⟩ := hh
  have hfe : f = e := realization_unique (conjugation τ e he) hφ (fun _ _ ↦ rfl)
  ext x
  apply (algebraMap K S).injective
  rw [← he, ← hf, hfe]

end Nyll.NeukirchUchida.Local

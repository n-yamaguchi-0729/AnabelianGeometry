/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Brauer.Coordinates
public import Nyll.ClassFieldTheory.Algebra.Brauer.RestrictionNaturality

/-! # Compatibility with restriction of Brauer classes -/

public section

open ClassFieldTheory.Brauer CategoryTheory TopRep ContinuousCohomology
open TopRep.TrivialDegreeTwoCocycles

namespace Nyll.NeukirchUchida.Detection

universe u
variable {K L : Type u} [Field K] [Field L] {p : ℕ} [NeZero p] {ζ : Kˣ}

local notation "Ω" => SeparableClosure K
local notation "Γ" => Gal(Ω/K)
local notation "Ψ" => SeparableClosure L
local notation "Δ" => Gal(Ψ/L)

variable (f : K →+* L) (j : SeparableClosure K →+* SeparableClosure L)
    (r : Gal(SeparableClosure L/L) →ₜ* Gal(SeparableClosure K/K))
    (hj : ∀ x : K, j (algebraMap K (SeparableClosure K) x) =
      algebraMap L (SeparableClosure L) (f x))
    (hr : ∀ σ x, j (r σ x) = σ (j x))

include hj in
theorem muEquiv_map (hζ : IsPrimitiveRoot ζ p) (a : ZMod p) :
    (Units.map j.toMonoidHom).toAdditive
        (show Additive Ωˣ from separableMuInclusion K p (muEquiv hζ a)) =
      (show Additive Ψˣ from separableMuInclusion L p (muEquiv (primitive_map hζ f) a)) := by
  rw [muEquiv_apply, muEquiv_apply, ← map_pow]
  apply Additive.toMul.injective
  apply Units.ext
  exact hj (ζ ^ a.val)

private theorem cycles_ext {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {X : TopRep.{u} ℤ G} {a b : cocycles X 2}
    (h : ∀ x y z, cocycleValue X a x y z = cocycleValue X b x y z) : a = b := by
  apply (ModuleCat.mono_iff_injective
    ((forget₂ (TopModuleCat ℤ) (ModuleCat ℤ)).map ((homogeneousCochains X).iCycles 2))).mp
    inferInstance
  change ((homogeneousCochains X).iCycles 2).hom a =
    ((homogeneousCochains X).iCycles 2).hom b
  apply Subtype.ext
  ext x y z
  exact h x y z

omit [NeZero p] in
private theorem inclusion_value (z : cocycles (separableMuTopRep K p) 2) (g h t : Γ) :
    cocycleValue (unitsRep K)
      (cocyclesMap (ContinuousMonoidHom.id Γ) (separableMuInclusion K p) 2 z) g h t =
    separableMuInclusion K p (cocycleValue (separableMuTopRep K p) z g h t) :=
  mappedRelativeCocycle_apply (X := separableMuTopRep K p) (Y := unitsRep K)
    (ContinuousMonoidHom.id Γ) (separableMuInclusion K p) z g h t

private theorem restriction_value (z : cocycles (unitsRep K) 2) (g h t : Δ) :
    cocycleValue (unitsRep L) (cocyclesMap r (galoisUnitsMap r j hr) 2 z) g h t =
      (show unitsRep L from (Units.map j.toMonoidHom).toAdditive
        (show Additive Ωˣ from cocycleValue (unitsRep K) z (r g) (r h) (r t))) :=
  mappedRelativeCocycle_apply r (galoisUnitsMap r j hr) z g h t

include hj hr in
private theorem cycle_restrict (hζ : IsPrimitiveRoot ζ p) (c : Γ → Γ → ZMod p)
    (z : cocycles (separableMuTopRep K p) 2) (w : cocycles (separableMuTopRep L p) 2)
    (hz : Represents (muEquiv hζ) c z)
    (hw : Represents (muEquiv (primitive_map hζ f)) (fun g k ↦ c (r g) (r k)) w) :
    cocyclesMap (ContinuousMonoidHom.id Δ) (separableMuInclusion L p) 2 w =
      cocyclesMap r (galoisUnitsMap r j hr) 2
        (cocyclesMap (ContinuousMonoidHom.id Γ) (separableMuInclusion K p) 2 z) := by
  apply cycles_ext (X := unitsRep L)
  intro x y t
  rw [inclusion_value, restriction_value, inclusion_value, hw, hz]
  simp only [map_mul, map_inv]
  exact (muEquiv_map f j hj hζ _).symm

include hj hr in
theorem BrauerClass.restrict {hζ : IsPrimitiveRoot ζ p} {c : Γ → Γ → ZMod p} {x : Br K}
    (h : BrauerClass hζ c x) (hc : Cocycle c) :
    BrauerClass (primitive_map hζ f) (fun g k ↦ c (r g) (r k))
      (ClassFieldTheory.Brauer.restrict f x) := by
  obtain ⟨z, hz, rfl⟩ := h
  have hζ' := primitive_map hζ f
  obtain ⟨w, hw⟩ := (hc.pull r.toMonoidHom r.continuous).exists_representative
    (muEquiv hζ') (mu_trivial hζ')
  refine ⟨w, hw, ?_⟩
  rw [← restrictOfEmbedding_eq_of_extends f r j hj hr, separableMuH2ToBr_π,
    separableMuH2ToBr_π, restrictOfEmbedding_π]
  exact congrArg (π (unitsRep L) 2) (cycle_restrict f j r hj hr hζ c z w hz hw)

end Nyll.NeukirchUchida.Detection

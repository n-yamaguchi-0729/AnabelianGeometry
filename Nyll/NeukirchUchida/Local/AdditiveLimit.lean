/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Local.IsometryLimit

/-! # Compactness of additive isometries -/

public section

namespace Nyll.NeukirchUchida.Local

open LocalFieldTheory LocalFieldTheory.IsNonarchimedeanLocalField
open scoped ValuativeRel

variable {K L : Type*} [Field K] [Field L]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]

open Filter WithZero
open scoped Topology

local notation "v" => localIntegerValuation

variable {ι : Type*} {l : Filter ι}

/-- Compactness of normalized additive isometries between two local
fields. All limits use the same ultrafilter, including on inverses. -/
theorem exists_additive_limit (u : Ultrafilter ι) (a : ι → L ≃+ K)
    (ha : ∀ i x, v K (a i x) = v L x) :
    ∃ e : L ≃+ K, (∀ x, v K (e x) = v L x) ∧
      ∀ x, Tendsto (fun i ↦ a i x) (u : Filter ι) (𝓝 (e x)) := by
  have hs (i : ι) (y : K) : v L ((a i).symm y) = v K y := by
    rw [← ha i, AddEquiv.apply_symm_apply]
  have hf : AsymptoticIsometry (u : Filter ι) (fun i ↦ a i) :=
    ⟨fun x ↦ Eventually.of_forall (fun i ↦ ha i x), fun {_ _} _ ↦
      Eventually.of_forall fun i ↦ by rw [← map_sub, ha]⟩
  have hg : AsymptoticIsometry (u : Filter ι) (fun i ↦ (a i).symm) :=
    ⟨fun y ↦ Eventually.of_forall (fun i ↦ hs i y), fun {_ _} _ ↦
      Eventually.of_forall fun i ↦ by rw [← map_sub, hs]⟩
  obtain ⟨e, he, ht⟩ := isometric_limit hf hg
    (fun x ↦ Eventually.of_forall fun i ↦ (a i).symm_apply_apply x)
    (fun y ↦ Eventually.of_forall fun i ↦ (a i).apply_symm_apply y)
  refine ⟨⟨e, fun x y ↦ ?_⟩, he, ht⟩
  apply tendsto_nhds_unique_of_eventuallyEq (ht (x + y)) ((ht x).add (ht y))
  exact Eventually.of_forall fun i ↦ map_add (a i) x y

end Nyll.NeukirchUchida.Local

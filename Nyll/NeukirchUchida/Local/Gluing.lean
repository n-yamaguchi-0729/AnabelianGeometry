/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.CofinalRealization
public import Nyll.NeukirchUchida.Local.FiniteLimit

/-! # Gluing independent local realizations on cofinal finite quotients -/

public section

namespace Nyll.NeukirchUchida.Local

open GaloisLevel LocalFieldTheory IntermediateField Filter
open scoped Topology

variable {K L A B : Type*} [Field K] [Field L] [Field A] [Field B]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    [Algebra K A] [Algebra L B] [IsGalois K A] [IsGalois L B]
    (φ : Gal(A/K) ≃ₜ* Gal(B/L))

/-- An equivariant isomorphism at each member of a cofinal collection
suffices. No compatibility or uniform choice of a base isomorphism is
assumed. Pass to one common ultrafilter so the overlap and translate
equations survive simultaneously on every open fixed field. -/
theorem realization_of_cofinal (h : CofinalRealization φ) :
    ∃ e : B ≃+* A, ∀ (g : Gal(A/K)) (x : B), φ g x = e.symm (g (e x)) := by
  obtain ⟨f, hf⟩ := h.family
  obtain ⟨u, hu⟩ := (exists_ultrafilter_iff
    (f := atTop (α := FiniteGaloisIntermediateField K A))).mpr inferInstance
  let := ambientNorm K A
  choose e he using fun H ↦ exists_level_limit φ u H (f H)
  have heq (H J : OpenSubgroup Gal(A/K)) (g : Gal(A/K))
      (x : imageFixedField φ H) (y : imageFixedField φ J) (hxy : φ g x = y) :
      g (e H x) = (e J y : A) := by
    have hlim : Tendsto (fun i ↦ (f J i y : A)) (u : Filter _) (𝓝 (e J y : A)) := he J 1 y
    exact tendsto_nhds_unique_of_eventuallyEq (he H g x) hlim (hu (hf H J g x y hxy))
  obtain ⟨a, ⟨-, ha⟩, -⟩ := existsUnique_glue φ e (fun H J _ x y hxy ↦
    heq J H 1 x y (by rw [map_one]; exact hxy)) (fun H ↦ heq H H)
  exact ⟨a, ha⟩

/-- A finite Galois criterion valid for arbitrary Galois extensions of
nonarchimedean local fields, in mixed and equal characteristic. -/
theorem realization_iff_cofinal :
    (∃ e : B ≃+* A, ∀ (g : Gal(A/K)) (x : B), φ g x = e.symm (g (e x))) ↔
      CofinalRealization φ :=
  ⟨fun ⟨e, he⟩ ↦ cofinal_of_realization e he, realization_of_cofinal φ⟩

end Nyll.NeukirchUchida.Local

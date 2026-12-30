/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.Cohomology.Cech.OrderedAffineCoverCech
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Nyll.SchemeTheory.Cohomology.Sheaves.ModuleSheafPresheaf
public import Nyll.SchemeTheory.Modules.Functoriality.PullbackLocalSection
public import Nyll.AlgebraicCurves.Geometry.Schemes.Covers.OrderedAffineCoverComap
public import Nyll.SchemeTheory.Cohomology.Cech.TwoChartCech
public import Nyll.AlgebraicCurves.Geometry.Picard.Functor.Functor
public import Nyll.SchemeTheory.RingTheory.Flat.ModuleFlatProjectiveKerBijectiveKerBaseChangeHom
public import Nyll.AlgebraicCurves.Cohomology.Cech.Comparison.BaseChangeEquiv
public import Nyll.AlgebraicCurves.Cohomology.Sheaves.Complexes.FlatCochainModules
public import Nyll.AlgebraicCurves.Cohomology.Cech.Comparison.FiniteModules
public import Nyll.AlgebraicCurves.Cohomology.Sheaves.BaseChange.SectionsBaseChangeEquiv
public import Nyll.AlgebraicCurves.Cohomology.Sheaves.Complexes.DZeroModulesEqZeroIffUnique
public import Nyll.AlgebraicCurves.Cohomology.Sheaves.Coherent.QuasicoherentModules
public import Nyll.AlgebraicCurves.Cohomology.Cech.Comparison.EquivModulesOrderEmbedding
public import Nyll.AlgebraicCurves.Cohomology.Sheaves.Vanishing.SectionsTopEquivH0Modules

/-!
# Global sections with acyclic fibres

On each fibre the comparison of covers and the comparison of complexes give
one equivalence on the quotient of cycles. The vanishing hypothesis therefore
implies exactness for the tensor of the original complex with every field.
-/

@[expose] public section

open AlgebraicGeometry.Scheme.Modules (toOModulePresheaf toOModulePresheaf_res_apply)

open _root_.AlgebraicGeometry.OModulePresheaf
  (toCochain sectionsEquivH0 coe_sectionsEquivH0)

section ProofImplementation

namespace AlgebraicCurves.Cohomology.Proofs.ProjectiveSectionsBaseChange
universe u

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TopologicalSpace TensorProduct

namespace Engine19


open _root_.AlgebraicGeometry.Scheme.TwoAffineOpenCover


theorem ker_le_range_of_subsingleton {A : Type u} [CommRing A] {C0 C1 C2 H : Type u}
    [AddCommGroup C0] [Module A C0] [AddCommGroup C1] [Module A C1] [AddCommGroup C2] [Module A C2]
    [AddCommGroup H] [Module A H] [Subsingleton H]
    (d0 : C0 →ₗ[A] C1) (d1 : C1 →ₗ[A] C2) (φ : LinearMap.ker d1 →ₗ[A] H)
    (hφ : LinearMap.ker φ = (LinearMap.range d0).comap (LinearMap.ker d1).subtype) :
    LinearMap.ker d1 ≤ LinearMap.range d0 := by
  intro x hx
  let z : LinearMap.ker d1 := ⟨x, hx⟩
  have zero : φ = 0 := LinearMap.ext fun _ => Subsingleton.elim _ _
  have allCycles := hφ.symm
  rw [zero, LinearMap.ker_zero] at allCycles
  change z ∈ (LinearMap.range d0).comap (LinearMap.ker d1).subtype
  rw [allCycles]
  exact Submodule.mem_top

private theorem ker_le_range_of_subsingleton_quotient {A : Type u} [CommRing A] {C0 C1 C2 : Type u}
    [AddCommGroup C0] [Module A C0] [AddCommGroup C1] [Module A C1] [AddCommGroup C2] [Module A C2]
    (d0 : C0 →ₗ[A] C1) (d1 : C1 →ₗ[A] C2)
    (h : Subsingleton (LinearMap.ker d1 ⧸
      (LinearMap.range d0).comap (LinearMap.ker d1).subtype)) :
    LinearMap.ker d1 ≤ LinearMap.range d0 := by
  intro x hx
  let z : LinearMap.ker d1 := ⟨x, hx⟩
  have hz := h.elim (Submodule.Quotient.mk z) 0
  rw [Submodule.Quotient.mk_eq_zero] at hz
  exact hz

theorem main
    {R : Type u} [CommRing R] [IsNoetherianRing R] {X : Scheme.{u}} (f : X ⟶ Spec (.of R))
    [IsProper f] [Flat f] (M : X.Modules)
    (htriv : ∀ x : X, ∃ (U : X.Opens), x ∈ U ∧
      Nonempty ((Scheme.Modules.pullback U.ι).obj M ≅ SheafOfModules.unit U.toScheme.ringCatSheaf))
    (hH : ∀ (K : Type u) [Field K] [Algebra R K],
      ∃ 𝒲 : (Limits.pullback f (Scheme.TwoAffineOpenCover.specMap R K)).OrderedAffineCover, ∀ i : ℕ,
        Subsingleton ((toOModulePresheaf (Limits.pullback.snd f
          (Scheme.TwoAffineOpenCover.specMap R K))
          ((Scheme.Modules.pullback (Limits.pullback.fst f (Scheme.TwoAffineOpenCover.specMap R
            K))).obj M)).HSucc 𝒲 i)) :
    (letI := Scheme.TwoAffineOpenCover.moduleSectionsOfHom f M ⊤
     Module.Finite R Γ(M, ⊤) ∧ Module.Projective R Γ(M, ⊤)) ∧
    ∀ (A : Type u) [CommRing A] [Algebra R A],
      letI := Scheme.TwoAffineOpenCover.moduleSectionsOfHom f M ⊤
      letI := Scheme.TwoAffineOpenCover.moduleSectionsOfHom
        (Limits.pullback.snd f (Scheme.TwoAffineOpenCover.specMap R A))
        ((Scheme.Modules.pullback (Limits.pullback.fst f (Scheme.TwoAffineOpenCover.specMap R
          A))).obj M)
        ((Limits.pullback.fst f (Scheme.TwoAffineOpenCover.specMap R A)) ⁻¹ᵁ ⊤)
      ∃ e : A ⊗[R] Γ(M, ⊤) ≃ₗ[A]
          Γ((Scheme.Modules.pullback (Limits.pullback.fst f (Scheme.TwoAffineOpenCover.specMap R
            A))).obj M, (Limits.pullback.fst f (Scheme.TwoAffineOpenCover.specMap R A)) ⁻¹ᵁ ⊤),
        ∀ (a : A) (m : Γ(M, ⊤)),
          e (a ⊗ₜ[R] m) = a • Scheme.Modules.pullbackLocalSection (Limits.pullback.fst f
            (Scheme.TwoAffineOpenCover.specMap R A)) m := by
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  let U := Scheme.OrderedAffineCover.ofCompact X
  let F := toOModulePresheaf f M
  have : ∀ i, Module.Flat R (F.cochain U i) :=
    OModulePresheaf.flat_cochain_ofModules_of_locallyTrivial f M htriv U
  have exactFibre (K : Type u) [Field K] [Algebra R K] (i : ℕ) :
      LinearMap.ker ((F.d U (i + 1)).baseChange K) ≤ LinearMap.range ((F.d U i).baseChange K) := by
    let p := Limits.pullback.fst f (specMap R K)
    let q := Limits.pullback.snd f (specMap R K)
    let N := (Scheme.Modules.pullback p).obj M
    let G := toOModulePresheaf q N
    let V := U.baseChange f K
    let d (j : ℕ) := (F.d U j).baseChange K
    obtain ⟨E, square, _⟩ :=
      OModulePresheaf.exists_cochain_baseChange_equiv_of_locallyTrivial f U M htriv K
    have comm (j : ℕ) (x : K ⊗[R] F.cochain U j) :
        E (j + 1) (d j x) = G.d V j (E j x) := LinearMap.congr_fun (square j) x
    let base := LinearEquiv.cochainQuotientEquiv d (G.d V) E comm i
    obtain ⟨W, vanish⟩ := hH K
    have line : Scheme.Modules.IsInvertible M := ⟨htriv⟩
    have qc := OModulePresheaf.isQuasicoherent_ofModules_of_locallyTrivial q N
      (line.pullback p).exists_trivialization
    obtain ⟨cover⟩ :=
      (OModulePresheaf.nonempty_cechEquiv_ofModules_of_isQuasicoherent_of_isSeparated
        q N qc V W).2 i
    have : Subsingleton (G.HSucc W i) := vanish i
    exact ker_le_range_of_subsingleton_quotient (d i) (d (i + 1))
      (base.trans cover).toEquiv.subsingleton
  obtain ⟨low, high⟩ := OModulePresheaf.cechFinite_ofModules_of_locallyTrivial f M htriv U
  obtain ⟨proj, stable, _⟩ :=
    Module.Flat.projective_ker_and_bijective_kerBaseChangeHom_of_forall_ker_baseChange_le_range
      (F.cochain U) (F.d U) (F.d_comp_d U) (Fintype.card U.ι)
      (fun _ h => F.subsingleton_cochain_of_card_le U h) low high exactFibre
  constructor
  · let := moduleSectionsOfHom f M ⊤
    have : Module.Finite R (F.H0 U) := low
    have : Module.Projective R (F.H0 U) := proj
    let sections := (sectionsEquivH0 f M U).symm
    exact ⟨Module.Finite.equiv sections, Module.Projective.of_equiv sections⟩
  · intro A _ _
    exact OModulePresheaf.exists_sectionsBaseChangeEquiv_of_bijective_ker f U M htriv A (stable A)

end Engine19

end
end AlgebraicCurves.Cohomology.Proofs.ProjectiveSectionsBaseChange

namespace AlgebraicGeometry.Scheme.Modules

open _root_.AlgebraicCurves.Cohomology.Proofs.ProjectiveSectionsBaseChange
universe u


open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.AlgebraicGeometry
  _root_.TensorProduct in
theorem finite_projective_sections_and_baseChange_equiv_of_subsingleton_HSucc
    {R : Type u} [CommRing R] [IsNoetherianRing R] {X : Scheme.{u}} (f : X ⟶ Spec (.of R))
    [IsProper f] [Flat f] (M : X.Modules)
    (htriv : ∀ x : X, ∃ (U : X.Opens), x ∈ U ∧
      Nonempty ((Scheme.Modules.pullback U.ι).obj M ≅ SheafOfModules.unit U.toScheme.ringCatSheaf))
    (hH : ∀ (K : Type u) [Field K] [Algebra R K],
      ∃ 𝒲 : (Limits.pullback f (Scheme.TwoAffineOpenCover.specMap R K)).OrderedAffineCover, ∀ i : ℕ,
        Subsingleton ((toOModulePresheaf (Limits.pullback.snd f
          (Scheme.TwoAffineOpenCover.specMap R K))
          ((Scheme.Modules.pullback (Limits.pullback.fst f (Scheme.TwoAffineOpenCover.specMap R
            K))).obj M)).HSucc 𝒲 i)) :
    (letI := Scheme.TwoAffineOpenCover.moduleSectionsOfHom f M ⊤
     Module.Finite R Γ(M, ⊤) ∧ Module.Projective R Γ(M, ⊤)) ∧
    ∀ (A : Type u) [CommRing A] [Algebra R A],
      letI := Scheme.TwoAffineOpenCover.moduleSectionsOfHom f M ⊤
      letI := Scheme.TwoAffineOpenCover.moduleSectionsOfHom
        (Limits.pullback.snd f (Scheme.TwoAffineOpenCover.specMap R A))
        ((Scheme.Modules.pullback (Limits.pullback.fst f (Scheme.TwoAffineOpenCover.specMap R
          A))).obj M)
        ((Limits.pullback.fst f (Scheme.TwoAffineOpenCover.specMap R A)) ⁻¹ᵁ ⊤)
      ∃ e : A ⊗[R] Γ(M, ⊤) ≃ₗ[A]
          Γ((Scheme.Modules.pullback (Limits.pullback.fst f (Scheme.TwoAffineOpenCover.specMap R
            A))).obj M, (Limits.pullback.fst f (Scheme.TwoAffineOpenCover.specMap R A)) ⁻¹ᵁ ⊤),
        ∀ (a : A) (m : Γ(M, ⊤)),
          e (a ⊗ₜ[R] m) = a • Scheme.Modules.pullbackLocalSection (Limits.pullback.fst f
            (Scheme.TwoAffineOpenCover.specMap R A)) m :=
  Engine19.main f M htriv hH
end AlgebraicGeometry.Scheme.Modules
end ProofImplementation

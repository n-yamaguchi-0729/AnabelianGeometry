/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.RingTheory.Flat.Basic
import Mathlib.Algebra.Homology.Embedding.ExtendHomology
import Mathlib.Algebra.Homology.Embedding.HomEquiv
import Nyll.SchemeTheory.HomologicalAlgebra.CochainModuleComparison
import Nyll.SchemeTheory.HomologicalAlgebra.ModuleQuasiIsoBaseChange
import StacksFrontier.Homology.Perfect.Basic
import StacksFrontier.Homology.PseudoCoherent.Coherent

/-!
# Finite projective replacements of bounded flat complexes

Over a Noetherian ring, Stacks Tag 066E gives pseudo-coherence from finite cohomology,
and Tag 0658 gives a finite projective representative in the original degree range.
The comparison is represented by a chain map from the projective complex.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits HomologicalComplex

universe u

attribute [local instance] HasDerivedCategory.standard

private theorem quasiIso_homRestrict {R : Type u} [CommRing R]
    (P : CochainComplex (ModuleCat.{u} R) ℤ) [P.IsStrictlyGE 0]
    (D : CochainComplex (ModuleCat.{u} R) ℕ)
    (φ : P ⟶ D.extend ComplexShape.embeddingUpNat) [QuasiIso φ] :
    QuasiIso (ComplexShape.embeddingUpNat.homRestrict φ) := by
  let e := ComplexShape.embeddingUpNat
  have : P.IsStrictlySupported e := ⟨fun i hi ↦ by
    refine P.isZero_of_isStrictlyGE 0 i (lt_of_not_ge fun hi' ↦ hi i.toNat ?_)
    exact Int.toNat_of_nonneg hi'⟩
  have hmap : extendMap (e.homRestrict φ) e = P.ιStupidTrunc e ≫ φ := by
    apply HomologicalComplex.hom_ext
    rintro (j | j)
    · change (extendMap (e.homRestrict φ) e).f (e.f j) = (P.ιStupidTrunc e ≫ φ).f (e.f j)
      simp only [extendMap_f (e.homRestrict φ) e rfl, e.homRestrict_f φ rfl,
        ιStupidTrunc_f, ιStupidTruncf_eq, restrictionXIso, eqToIso_refl, Iso.refl_hom,
        Category.id_comp, HomologicalComplex.comp_f, Category.assoc, Iso.hom_inv_id,
        Category.comp_id]
    · have away : ∀ k, e.f k ≠ Int.negSucc j := by
        intro k
        change (k : ℤ) ≠ _
        omega
      exact ((P.restriction e).isZero_extend_X e _ away).eq_of_src _ _
  apply (quasiIso_extendMap_iff _ e).mp
  rw [hmap]
  infer_instance

/-- A bounded flat complex with finite cohomology admits a finite projective replacement
in the same degrees. -/
theorem Module.exists_projective_complex_quasiIso_of_flat_complex
    (R : Type u) [CommRing R] [IsNoetherianRing R]
    (C : ℕ → Type u) [∀ i, AddCommGroup (C i)] [∀ i, Module R (C i)] [∀ i, Module.Flat R (C i)]
    (d : ∀ i, C i →ₗ[R] C (i + 1)) (hdd : ∀ i, d (i + 1) ∘ₗ d i = 0)
    (n : ℕ) (hbdd : ∀ i, n < i → Subsingleton (C i))
    (hfin0 : Module.Finite R (LinearMap.ker (d 0)))
    (hfin : ∀ i, Module.Finite R
      (LinearMap.ker (d (i + 1)) ⧸ (LinearMap.range (d i)).comap (LinearMap.ker (d (i +
        1))).subtype)) :
    ∃ (K : ℕ → Type u) (_ : ∀ i, AddCommGroup (K i)) (_ : ∀ i, Module R (K i))
      (_ : ∀ i, Module.Finite R (K i)) (_ : ∀ i, Module.Projective R (K i))
      (δ : ∀ i, K i →ₗ[R] K (i + 1)) (_ : ∀ i, δ (i + 1) ∘ₗ δ i = 0) (_ : ∀ i, n < i →
        Subsingleton (K i))
      (φ : ∀ i, K i →ₗ[R] C i) (_ : ∀ i, d i ∘ₗ φ i = φ (i + 1) ∘ₗ δ i),
      (∀ x : K 0, δ 0 x = 0 → φ 0 x = 0 → x = 0) ∧
      (∀ y : C 0, d 0 y = 0 → ∃ x : K 0, δ 0 x = 0 ∧ φ 0 x = y) ∧
      (∀ (i : ℕ) (x : K (i + 1)), δ (i + 1) x = 0 → φ (i + 1) x ∈ LinearMap.range (d i) →
        x ∈ LinearMap.range (δ i)) ∧
      (∀ (i : ℕ) (y : C (i + 1)), d (i + 1) y = 0 →
        ∃ x : K (i + 1), δ (i + 1) x = 0 ∧ φ (i + 1) x - y ∈ LinearMap.range (d i)) := by
  let D : CochainComplex (ModuleCat.{u} R) ℕ :=
    CochainComplex.of (fun i ↦ ModuleCat.of R (C i)) (fun i ↦ ModuleCat.ofHom (d i))
      (fun i ↦ ModuleCat.hom_ext (hdd i))
  have hD (i : ℕ) : D.d i (i + 1) = ModuleCat.ofHom (d i) :=
    by apply CochainComplex.of_d
  have hH (i : ℕ) : Module.Finite R (D.homology i) := by
    cases i with
    | zero =>
      have : Module.Finite R (LinearMap.ker (D.d 0 1).hom) := by
        rw [hD]
        exact hfin0
      exact Module.Finite.equiv D.moduleCatHomologyZeroLinearEquiv.symm
    | succ i =>
      have : Module.Finite R (LinearMap.ker (D.d (i + 1) (i + 1 + 1)).hom ⧸
          (LinearMap.range (D.d i (i + 1)).hom).comap
            (LinearMap.ker (D.d (i + 1) (i + 1 + 1)).hom).subtype) := by
        rw [hD (i + 1), hD i]
        exact hfin i
      exact Module.Finite.equiv (D.moduleCatHomologySuccLinearEquiv i).symm
  let e := ComplexShape.embeddingUpNat
  let E := D.extend e
  have hEge : CochainComplex.IsStrictlyGE E 0 :=
    inferInstanceAs (CochainComplex.IsStrictlyGE (D.extend ComplexShape.embeddingUpNat) 0)
  obtain ⟨hEle, hflat⟩ : CochainComplex.IsStrictlyLE E (n : ℤ) ∧ ∀ i : ℤ, Module.Flat R (E.X i) :=
    D.extendUpNat_bounded_flat n hbdd (fun i => inferInstanceAs (Module.Flat R (C i)))
  let Q := DerivedCategory.Q (C := ModuleCat.{u} R)
  let H (i : ℤ) := (DerivedCategory.homologyFunctorFactors (ModuleCat.{u} R) i).app E
  have hfinite (i : ℤ) :
      Module.Finite R ((DerivedCategory.homologyFunctor (ModuleCat.{u} R) i).obj (Q.obj E)) := by
    suffices fin : Module.Finite R ((homologyFunctor (ModuleCat.{u} R)
        (ComplexShape.up ℤ) i).obj E) from Module.Finite.equiv (H i).toLinearEquiv.symm
    change Module.Finite R (E.homology i)
    cases i with
    | ofNat j =>
      have finite := hH j
      exact Module.Finite.equiv (D.extendHomologyIso e
        (show e.f j = Int.ofNat j from rfl)).toLinearEquiv.symm
    | negSucc j =>
      have small := ModuleCat.subsingleton_of_isZero
        (CochainComplex.isZero_of_isGE E 0 (Int.negSucc j) (by omega))
      infer_instance
  have hpseudo : StacksDraft.PseudoCoherence.IsPseudoCoherent (Q.obj E) :=
    (StacksDraft.PseudoCoherence.pseudoCoherent_iff_boundedAbove_finite_homology
      (Q.obj E) 0 R).2.1.mpr
      ⟨⟨n, fun i hi ↦ (CochainComplex.isZero_of_isLE E n i hi).of_iso (H i)⟩, hfinite⟩
  have hrep : StacksDraft.Perfect.HasFlatRepresentative (Q.obj E) 0 n :=
    ⟨E, hflat, hEge, hEle, ⟨Iso.refl _⟩⟩
  obtain ⟨P, hP, hPge, hPle, ⟨j⟩⟩ :=
    (StacksDraft.Perfect.isPerfect_iff_pseudoCoherent_and_finiteTorDimension.{u, u} (Q.obj E)).2
      0 n hpseudo hrep
  have (i : ℤ) : CategoryTheory.Projective (P.X i) := by
    have := (hP i).2
    infer_instance
  have : P.IsKProjective := CochainComplex.isKProjective_of_projective P n
  obtain ⟨γ, hγ⟩ := StacksDraft.PseudoCoherence.exists_chainMap_of_isKProjective P E j.inv
  have : IsIso (Q.map γ) := by rw [hγ]; infer_instance
  have : QuasiIso γ := (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mp inferInstance
  let P₀ := P.restriction e
  let ψ := e.homRestrict γ
  have : QuasiIso ψ := quasiIso_homRestrict P D γ
  let δ (i : ℕ) := (P₀.d i (i + 1)).hom
  let φ (i : ℕ) := (ψ.f i).hom
  have hφ (i : ℕ) : d i ∘ₗ φ i = φ (i + 1) ∘ₗ δ i := by
    have h := ψ.comm i (i + 1)
    rw [hD] at h
    exact congrArg ModuleCat.Hom.hom h
  refine ⟨fun i ↦ P₀.X i, fun _ ↦ inferInstance, fun _ ↦ inferInstance,
    fun i ↦ (hP (e.f i)).1, fun i ↦ (hP (e.f i)).2, δ,
    fun i ↦ congrArg ModuleCat.Hom.hom (P₀.d_comp_d i (i + 1) (i + 1 + 1)),
    fun i hi ↦ ModuleCat.subsingleton_of_isZero
      (P.isZero_of_isStrictlyLE n (e.f i) (by change (n : ℤ) < (i : ℤ); exact_mod_cast hi)),
    φ, hφ, ?_⟩
  have hψ := (CochainComplex.quasiIso_iff_elementwise ψ).mp inferInstance
  simpa only [hD, LinearMap.mem_range] using! hψ

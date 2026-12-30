/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.Homology.Embedding.CochainComplex
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Tower
import Nyll.SchemeTheory.HomologicalAlgebra.CochainModuleComparison
import StacksFrontier.Homology.DerivedIndexing.Extend
public import StacksFrontier.Homology.KFlat.TensorLeftQuasiIso

/-!
# Base change of quasi-isomorphisms of bounded flat complexes

Extend the complexes by zero to integer degrees and use the Stacks theorem that
tensoring preserves quasi-isomorphisms between bounded above complexes of flat modules.
-/

@[expose] public section

open CategoryTheory CategoryTheory.MonoidalCategory HomologicalComplex
open scoped TensorProduct

universe u

/-- Extension by zero to integer degrees preserves the upper bound and degreewise flatness. -/
theorem CochainComplex.extendUpNat_bounded_flat {R : Type u} [CommRing R]
    (K : CochainComplex (ModuleCat.{u} R) ℕ) (n : ℕ)
    (hbdd : ∀ i : ℕ, n < i → Subsingleton (K.X i)) (hflat : ∀ i, Module.Flat R (K.X i)) :
    CochainComplex.IsStrictlyLE (K.extend ComplexShape.embeddingUpNat) (n : ℤ) ∧
      ∀ i : ℤ, Module.Flat R ((K.extend ComplexShape.embeddingUpNat).X i) := by
  let e := ComplexShape.embeddingUpNat
  have atNat (j : ℕ) : (K.extend e).X (j : ℤ) ≅ K.X j := K.extendXIso e rfl
  constructor
  · apply (CochainComplex.isStrictlyLE_iff _ _).mpr
    rintro (j | j) hi
    · change (n : ℤ) < (j : ℤ) at hi
      have small := hbdd j (by omega)
      exact (ModuleCat.isZero_of_subsingleton (K.X j)).of_iso (atNat j)
    · omega
  · rintro (j | j)
    · have flat := hflat j
      exact Module.Flat.of_linearEquiv (atNat j).toLinearEquiv
    · have away : ∀ k, e.f k ≠ Int.negSucc j := by
        intro k
        change (k : ℤ) ≠ _
        omega
      have small := ModuleCat.subsingleton_of_isZero (K.isZero_extend_X e _ away)
      infer_instance

/-- The component differential after tensoring is the tensor of the differential. -/
private theorem tensorLeft_differential {R : Type u} [CommRing R]
    (M : ModuleCat.{u} R) (P : CochainComplex (ModuleCat.{u} R) ℕ) (i : ℕ) :
    ((((tensorLeft M).mapHomologicalComplex (ComplexShape.up ℕ)).obj P).d i (i + 1)).hom =
      (P.d i (i + 1)).hom.lTensor M := by
  change (M ◁ P.d i (i + 1)).hom = _
  rw [ModuleCat.hom_whiskerLeft]

private theorem quasiIso_tensorLeft_upNat {R : Type u} [CommRing R]
    (M : ModuleCat.{u} R) {K L : CochainComplex (ModuleCat.{u} R) ℕ} (f : K ⟶ L)
    [QuasiIso f] (n : ℕ)
    (hKbdd : ∀ i, n < i → Subsingleton (K.X i)) (hLbdd : ∀ i, n < i → Subsingleton (L.X i))
    (hKflat : ∀ i, Module.Flat R (K.X i)) (hLflat : ∀ i, Module.Flat R (L.X i)) :
    QuasiIso (((tensorLeft M).mapHomologicalComplex (ComplexShape.up ℕ)).map f) := by
  let e := ComplexShape.embeddingUpNat
  let F := tensorLeft M
  let Fℕ := F.mapHomologicalComplex (ComplexShape.up ℕ)
  let Fℤ := F.mapHomologicalComplex (ComplexShape.up ℤ)
  let ex := e.extendFunctor (ModuleCat.{u} R)
  let iso : Fℕ ⋙ ex ≅ ex ⋙ Fℤ := Stacks.DerivedIndexing.mapExtendNatIso F e
  obtain ⟨hKb, hKf⟩ := K.extendUpNat_bounded_flat n hKbdd hKflat
  obtain ⟨hLb, hLf⟩ := L.extendUpNat_bounded_flat n hLbdd hLflat
  have : QuasiIso (extendMap f e) := (quasiIso_extendMap_iff f e).mpr inferInstance
  have : QuasiIso ((ex ⋙ Fℤ).map f) :=
    CochainComplex.KFlat.quasiIso_tensorLeft_map_of_flat M (extendMap f e) n n
  have : QuasiIso ((Fℕ ⋙ ex).map f ≫ (iso.app L).hom) := by
    change QuasiIso ((Fℕ ⋙ ex).map f ≫ iso.hom.app L)
    rw [iso.hom.naturality]
    infer_instance
  have h : QuasiIso ((Fℕ ⋙ ex).map f) :=
    (quasiIso_iff_comp_right _ (iso.app L).hom).mp inferInstance
  exact (quasiIso_extendMap_iff (Fℕ.map f) e).mp h

/-- A quasi-isomorphism between bounded flat complexes remains a quasi-isomorphism
after arbitrary extension of scalars. -/
theorem Module.quasiIso_baseChange_of_quasiIso_of_flat
    (R : Type u) [CommRing R]
    (K : ℕ → Type u) [∀ i, AddCommGroup (K i)] [∀ i, Module R (K i)] [∀ i, Module.Flat R (K i)]
    (δ : ∀ i, K i →ₗ[R] K (i + 1)) (hδδ : ∀ i, δ (i + 1) ∘ₗ δ i = 0)
    (C : ℕ → Type u) [∀ i, AddCommGroup (C i)] [∀ i, Module R (C i)] [∀ i, Module.Flat R (C i)]
    (d : ∀ i, C i →ₗ[R] C (i + 1)) (hdd : ∀ i, d (i + 1) ∘ₗ d i = 0)
    (n : ℕ) (hKbdd : ∀ i, n < i → Subsingleton (K i)) (hCbdd : ∀ i, n < i → Subsingleton (C i))
    (φ : ∀ i, K i →ₗ[R] C i) (hφ : ∀ i, d i ∘ₗ φ i = φ (i + 1) ∘ₗ δ i)
    (h0inj : ∀ x : K 0, δ 0 x = 0 → φ 0 x = 0 → x = 0)
    (h0surj : ∀ y : C 0, d 0 y = 0 → ∃ x : K 0, δ 0 x = 0 ∧ φ 0 x = y)
    (hinj : ∀ (i : ℕ) (x : K (i + 1)), δ (i + 1) x = 0 → φ (i + 1) x ∈ LinearMap.range (d i) →
      x ∈ LinearMap.range (δ i))
    (hsurj : ∀ (i : ℕ) (y : C (i + 1)), d (i + 1) y = 0 →
      ∃ x : K (i + 1), δ (i + 1) x = 0 ∧ φ (i + 1) x - y ∈ LinearMap.range (d i))
    (A : Type u) [CommRing A] [Algebra R A] :
    (∀ x : A ⊗[R] K 0, (δ 0).baseChange A x = 0 → (φ 0).baseChange A x = 0 → x = 0) ∧
    (∀ y : A ⊗[R] C 0, (d 0).baseChange A y = 0 →
      ∃ x : A ⊗[R] K 0, (δ 0).baseChange A x = 0 ∧ (φ 0).baseChange A x = y) ∧
    (∀ (i : ℕ) (x : A ⊗[R] K (i + 1)), (δ (i + 1)).baseChange A x = 0 →
      (φ (i + 1)).baseChange A x ∈ LinearMap.range ((d i).baseChange A) →
        x ∈ LinearMap.range ((δ i).baseChange A)) ∧
    (∀ (i : ℕ) (y : A ⊗[R] C (i + 1)), (d (i + 1)).baseChange A y = 0 →
      ∃ x : A ⊗[R] K (i + 1), (δ (i + 1)).baseChange A x = 0 ∧
        (φ (i + 1)).baseChange A x - y ∈ LinearMap.range ((d i).baseChange A)) := by
  let P : CochainComplex (ModuleCat.{u} R) ℕ :=
    CochainComplex.of (fun i ↦ ModuleCat.of R (K i)) (fun i ↦ ModuleCat.ofHom (δ i))
      (fun i ↦ ModuleCat.hom_ext (hδδ i))
  let Q : CochainComplex (ModuleCat.{u} R) ℕ :=
    CochainComplex.of (fun i ↦ ModuleCat.of R (C i)) (fun i ↦ ModuleCat.ofHom (d i))
      (fun i ↦ ModuleCat.hom_ext (hdd i))
  have hP (i : ℕ) : P.d i (i + 1) = ModuleCat.ofHom (δ i) := by
    apply CochainComplex.of_d
  have hQ (i : ℕ) : Q.d i (i + 1) = ModuleCat.ofHom (d i) := by
    apply CochainComplex.of_d
  let f : P ⟶ Q := CochainComplex.ofHom (fun i ↦ ModuleCat.ofHom (φ i)) (fun i ↦ by
    rw [hP, hQ]
    exact ModuleCat.hom_ext (hφ i).symm)
  have : QuasiIso f := (CochainComplex.quasiIso_iff_elementwise f).mpr (by
    simpa only [hP, hQ, LinearMap.mem_range] using!
      And.intro h0inj (And.intro h0surj (And.intro hinj hsurj)))
  let M := ModuleCat.of R A
  let F := (tensorLeft M).mapHomologicalComplex (ComplexShape.up ℕ)
  have hf : QuasiIso (F.map f) :=
    quasiIso_tensorLeft_upNat M f n hKbdd hCbdd
      (fun i ↦ inferInstanceAs (Module.Flat R (K i)))
      (fun i ↦ inferInstanceAs (Module.Flat R (C i)))
  have hp (i : ℕ) (x : A ⊗[R] K i) :
      (F.obj P).d i (i + 1) x = (δ i).baseChange A x := by
    have e := tensorLeft_differential M P i
    rw [hP] at e
    exact LinearMap.congr_fun e x
  have hq (i : ℕ) (x : A ⊗[R] C i) :
      (F.obj Q).d i (i + 1) x = (d i).baseChange A x := by
    have e := tensorLeft_differential M Q i
    rw [hQ] at e
    exact LinearMap.congr_fun e x
  have hφA (i : ℕ) (x : A ⊗[R] K i) : (F.map f).f i x = (φ i).baseChange A x := rfl
  simpa only [LinearMap.mem_range, hp, hq, hφA, LinearMap.baseChange_eq_lTensor] using!
    (CochainComplex.quasiIso_iff_elementwise (F.map f)).mp hf

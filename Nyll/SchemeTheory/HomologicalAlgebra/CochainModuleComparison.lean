/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.Homology.QuasiIso
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-! # Quasi-isomorphisms of cochain complexes of modules -/

@[expose] public section

open CategoryTheory HomologicalComplex

universe u v

namespace CochainComplex

/-- The boundaries inside the concrete kernel are the preimage of the differential's range. -/
theorem moduleCat_range_toCycles {R : Type u} [CommRing R]
    (S : ShortComplex (ModuleCat.{v} R)) :
    LinearMap.range S.moduleCatToCycles =
      (LinearMap.range S.f.hom).comap (LinearMap.ker S.g.hom).subtype :=
  LinearMap.range_codRestrict _ _ _

private theorem cycle_class_eq_zero {R : Type u} [CommRing R]
    (S : ShortComplex (ModuleCat.{v} R)) (x : LinearMap.ker S.g.hom) :
    (Submodule.Quotient.mk x : S.moduleCatLeftHomologyData.H) = 0 ↔
      (x : S.X₂) ∈ LinearMap.range S.f.hom := by
  change (Submodule.Quotient.mk x : _ ⧸ LinearMap.range S.moduleCatToCycles) = 0 ↔ _
  rw [Submodule.Quotient.mk_eq_zero, moduleCat_range_toCycles]; rfl

private theorem shortComplex_quasiIso_iff {R : Type u} [CommRing R]
    {S T : ShortComplex (ModuleCat.{v} R)} (φ : S ⟶ T) :
    ShortComplex.QuasiIso φ ↔
    ((∀ x : S.X₂, S.g x = 0 →
      φ.τ₂ x ∈ LinearMap.range T.f.hom → x ∈ LinearMap.range S.f.hom) ∧
    (∀ y : T.X₂, T.g y = 0 → ∃ x : S.X₂, S.g x = 0 ∧
      φ.τ₂ x - y ∈ LinearMap.range T.f.hom)) := by
  let m :=
    ShortComplex.leftHomologyMapData φ S.moduleCatLeftHomologyData T.moduleCatLeftHomologyData
  let k : LinearMap.ker S.g.hom →ₗ[R] LinearMap.ker T.g.hom := m.φK.hom
  have hval (x : LinearMap.ker S.g.hom) : (k x : T.X₂) = φ.τ₂ x :=
    LinearMap.congr_fun (congrArg ModuleCat.Hom.hom m.commi) x
  have hclass (x : LinearMap.ker S.g.hom) :
      m.φH (Submodule.Quotient.mk x) = Submodule.Quotient.mk (k x) :=
    LinearMap.congr_fun (congrArg ModuleCat.Hom.hom m.commπ) x
  constructor
  · intro h
    have : IsIso m.φH := m.quasiIso_iff.mp h
    have hm : Function.Bijective m.φH := (asIso m.φH).toLinearEquiv.bijective
    constructor
    · intro x hx hφx
      let z : LinearMap.ker S.g.hom := ⟨x, hx⟩
      have hz : (Submodule.Quotient.mk (k z) : T.moduleCatLeftHomologyData.H) = 0 :=
        (cycle_class_eq_zero T _).mpr (by rw [hval]; exact hφx)
      exact (cycle_class_eq_zero S z).mp
        (hm.1 ((hclass z).trans (hz.trans (map_zero m.φH.hom).symm)))
    · intro y hy
      let z : LinearMap.ker T.g.hom := ⟨y, hy⟩
      obtain ⟨v, hv⟩ := hm.2 (Submodule.Quotient.mk z)
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective (LinearMap.range S.moduleCatToCycles) v
      have heq : (Submodule.Quotient.mk (k x - z) : T.moduleCatLeftHomologyData.H) = 0 := by
        change (LinearMap.range T.moduleCatToCycles).mkQ (k x - z) = 0
        rw [map_sub, sub_eq_zero]
        exact (hclass x).symm.trans hv
      have hg := (cycle_class_eq_zero T _).mp heq
      change (k x : T.X₂) - y ∈ LinearMap.range T.f.hom at hg
      rw [hval] at hg
      exact ⟨x, x.property, hg⟩
  · rintro ⟨hinj, hsurj⟩
    apply m.quasiIso_iff.mpr
    apply (ConcreteCategory.isIso_iff_bijective m.φH).mpr
    constructor
    · apply (injective_iff_map_eq_zero m.φH.hom).mpr
      intro v hv
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective (LinearMap.range S.moduleCatToCycles) v
      have hφx := (cycle_class_eq_zero T (k x)).mp ((hclass x).symm.trans hv)
      rw [hval] at hφx
      exact (cycle_class_eq_zero S x).mpr (hinj x x.property hφx)
    · intro v
      obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective (LinearMap.range T.moduleCatToCycles) v
      obtain ⟨x, hx, hφx⟩ := hsurj y y.property
      let z : LinearMap.ker S.g.hom := ⟨x, hx⟩
      refine ⟨Submodule.Quotient.mk z, (hclass z).trans ?_⟩
      have hz : (Submodule.Quotient.mk (k z - y) : T.moduleCatLeftHomologyData.H) = 0 :=
        (cycle_class_eq_zero T _).mpr (by
          change (k z : T.X₂) - y.val ∈ LinearMap.range T.f.hom
          rw [hval]
          exact hφx)
      change (LinearMap.range T.moduleCatToCycles).mkQ (k z - y) = 0 at hz
      rwa [map_sub, sub_eq_zero] at hz

private theorem range_diagonal_zero {R : Type u} [CommRing R]
    (K : CochainComplex (ModuleCat.{v} R) ℕ) :
    LinearMap.range (K.d 0 0).hom = ⊥ := by
  rw [K.shape 0 0 (by decide), ModuleCat.hom_zero, LinearMap.range_zero]

/-- Degree-zero homology is the kernel of the first differential. -/
noncomputable def moduleCatHomologyZeroLinearEquiv {R : Type u} [CommRing R]
    (K : CochainComplex (ModuleCat.{v} R) ℕ) :
    K.homology 0 ≃ₗ[R] LinearMap.ker (K.d 0 1).hom := by
  let S := K.sc' 0 0 1
  have h : LinearMap.range S.moduleCatToCycles = ⊥ := by
    rw [moduleCat_range_toCycles S]
    change (LinearMap.range (K.d 0 0).hom).comap (LinearMap.ker S.g.hom).subtype = ⊥
    rw [K.shape 0 0 (by decide), ModuleCat.hom_zero, LinearMap.range_zero, Submodule.comap_bot]
    exact LinearMap.ker_eq_bot.mpr (Submodule.subtype_injective _)
  exact ((K.homologyIsoSc' 0 0 1 prev_nat_zero ((ComplexShape.up ℕ).next_eq' rfl)) ≪≫
    S.moduleCatHomologyIso).toLinearEquiv ≪≫ₗ Submodule.quotEquivOfEqBot _ h

/-- Positive-degree homology is the kernel of the outgoing differential modulo its boundaries. -/
noncomputable def moduleCatHomologySuccLinearEquiv {R : Type u} [CommRing R]
    (K : CochainComplex (ModuleCat.{v} R) ℕ) (i : ℕ) :
    K.homology (i + 1) ≃ₗ[R]
      (LinearMap.ker (K.d (i + 1) (i + 2)).hom ⧸
        (LinearMap.range (K.d i (i + 1)).hom).comap
          (LinearMap.ker (K.d (i + 1) (i + 2)).hom).subtype) :=
  let S := K.sc' i (i + 1) (i + 2)
  ((K.homologyIsoSc' i (i + 1) (i + 2) (prev_nat_succ i) ((ComplexShape.up ℕ).next_eq' rfl)) ≪≫
    S.moduleCatHomologyIso).toLinearEquiv ≪≫ₗ Submodule.quotEquivOfEq _ _
      (moduleCat_range_toCycles S)

/-- The kernel and boundary criteria for a quasi-isomorphism of nonnegative cochain complexes. -/
theorem quasiIso_iff_elementwise {R : Type u} [CommRing R]
    {K L : CochainComplex (ModuleCat.{v} R) ℕ} (f : K ⟶ L) :
    QuasiIso f ↔
      (∀ x : K.X 0, K.d 0 1 x = 0 → f.f 0 x = 0 → x = 0) ∧
      (∀ y : L.X 0, L.d 0 1 y = 0 → ∃ x : K.X 0, K.d 0 1 x = 0 ∧ f.f 0 x = y) ∧
      (∀ (i : ℕ) (x : K.X (i + 1)), K.d (i + 1) (i + 1 + 1) x = 0 →
        f.f (i + 1) x ∈ LinearMap.range (L.d i (i + 1)).hom →
        x ∈ LinearMap.range (K.d i (i + 1)).hom) ∧
      (∀ (i : ℕ) (y : L.X (i + 1)), L.d (i + 1) (i + 1 + 1) y = 0 →
        ∃ x : K.X (i + 1), K.d (i + 1) (i + 1 + 1) x = 0 ∧
          f.f (i + 1) x - y ∈ LinearMap.range (L.d i (i + 1)).hom) := by
  have h₀ := (quasiIsoAt₀_iff f).trans
    (shortComplex_quasiIso_iff ((shortComplexFunctor' _ _ 0 0 1).map f))
  have hs (i : ℕ) :=
    (quasiIsoAt_iff' f i (i + 1) (i + 1 + 1) (prev_nat_succ i)
      ((ComplexShape.up ℕ).next_eq' rfl)).trans (shortComplex_quasiIso_iff _)
  simp only [shortComplexFunctor'_obj_f, shortComplexFunctor'_obj_g,
    shortComplexFunctor'_map_τ₂] at h₀ hs
  erw [range_diagonal_zero K, range_diagonal_zero L] at h₀
  simp only [Submodule.mem_bot, sub_eq_zero] at h₀
  constructor
  · intro h
    have hnat := (quasiIso_iff f).mp h
    exact ⟨(h₀.mp (hnat 0)).1, (h₀.mp (hnat 0)).2,
      fun i ↦ ((hs i).mp (hnat (i + 1))).1, fun i ↦ ((hs i).mp (hnat (i + 1))).2⟩
  · rintro ⟨h0i, h0s, hi, hs'⟩
    apply (quasiIso_iff f).mpr
    intro i
    cases i with
    | zero => exact h₀.mpr ⟨h0i, h0s⟩
    | succ i => exact (hs i).mpr ⟨hi i, hs' i⟩

/-- A quasi-isomorphism identifies the degree-zero kernels and the higher quotients by
boundaries, by the maps induced on representatives. -/
theorem exists_kernel_and_quotient_equiv_of_quasiIso {R : Type u} [CommRing R]
    {K L : CochainComplex (ModuleCat.{v} R) ℕ} (f : K ⟶ L) [QuasiIso f] :
    (∃ e : LinearMap.ker (K.d 0 1).hom ≃ₗ[R] LinearMap.ker (L.d 0 1).hom,
      ∀ x : LinearMap.ker (K.d 0 1).hom, (e x : L.X 0) = f.f 0 x) ∧
    ∀ i : ℕ, ∃ e : (LinearMap.ker (K.d (i + 1) (i + 1 + 1)).hom ⧸
        (LinearMap.range (K.d i (i + 1)).hom).comap
          (LinearMap.ker (K.d (i + 1) (i + 1 + 1)).hom).subtype) ≃ₗ[R]
      (LinearMap.ker (L.d (i + 1) (i + 1 + 1)).hom ⧸
        (LinearMap.range (L.d i (i + 1)).hom).comap
          (LinearMap.ker (L.d (i + 1) (i + 1 + 1)).hom).subtype),
      ∀ (x : LinearMap.ker (K.d (i + 1) (i + 1 + 1)).hom)
        (y : LinearMap.ker (L.d (i + 1) (i + 1 + 1)).hom), (y : L.X (i + 1)) = f.f (i + 1) x →
          e (Submodule.Quotient.mk x) = Submodule.Quotient.mk y := by
  constructor
  · let S := K.sc' 0 0 1
    let T := L.sc' 0 0 1
    let g : S ⟶ T := (shortComplexFunctor' _ _ 0 0 1).map f
    have : ShortComplex.QuasiIso g := (quasiIsoAt₀_iff f).mp inferInstance
    let m :=
      ShortComplex.leftHomologyMapData g S.moduleCatLeftHomologyData T.moduleCatLeftHomologyData
    have : IsIso m.φH := m.quasiIso_iff.mp inferInstance
    have : IsIso S.moduleCatLeftHomologyData.π :=
      S.moduleCatLeftHomologyData.isIso_π (K.shape 0 0 (by decide))
    have : IsIso T.moduleCatLeftHomologyData.π :=
      T.moduleCatLeftHomologyData.isIso_π (L.shape 0 0 (by decide))
    have : IsIso (m.φK ≫ T.moduleCatLeftHomologyData.π) := by rw [← m.commπ]; infer_instance
    have : IsIso m.φK := IsIso.of_isIso_comp_right _ T.moduleCatLeftHomologyData.π
    exact ⟨(asIso m.φK).toLinearEquiv,
      fun x ↦ LinearMap.congr_fun (congrArg ModuleCat.Hom.hom m.commi) x⟩
  · intro i
    let S := K.sc' i (i + 1) (i + 1 + 1)
    let T := L.sc' i (i + 1) (i + 1 + 1)
    let g : S ⟶ T := (shortComplexFunctor' _ _ i (i + 1) (i + 1 + 1)).map f
    have : ShortComplex.QuasiIso g :=
      (quasiIsoAt_iff' f i (i + 1) (i + 1 + 1) (prev_nat_succ i)
        ((ComplexShape.up ℕ).next_eq' rfl)).mp inferInstance
    let m :=
      ShortComplex.leftHomologyMapData g S.moduleCatLeftHomologyData T.moduleCatLeftHomologyData
    have : IsIso m.φH := m.quasiIso_iff.mp inferInstance
    let eS := Submodule.quotEquivOfEq _ _ (moduleCat_range_toCycles S).symm
    let eT := Submodule.quotEquivOfEq _ _ (moduleCat_range_toCycles T)
    refine ⟨eS.trans ((asIso m.φH).toLinearEquiv.trans eT), fun x y hxy ↦ ?_⟩
    let k : LinearMap.ker S.g.hom →ₗ[R] LinearMap.ker T.g.hom := m.φK.hom
    have hval : (k x : T.X₂) = g.τ₂ (show S.X₂ from x.val) :=
      LinearMap.congr_fun (congrArg ModuleCat.Hom.hom m.commi) x
    change Submodule.Quotient.mk (k x) = Submodule.Quotient.mk y
    exact congrArg Submodule.Quotient.mk (Subtype.ext (hval.trans hxy.symm))

end CochainComplex

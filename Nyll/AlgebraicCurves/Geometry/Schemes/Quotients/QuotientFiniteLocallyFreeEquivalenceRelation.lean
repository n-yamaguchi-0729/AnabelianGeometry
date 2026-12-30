/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.Descent.AffineFiniteLocallyFreeQuotient
public import Nyll.SchemeTheory.Descent.FiniteQuotients
public import Nyll.AlgebraicCurves.Geometry.Schemes.Quotients.QuotientQuotientRestrict

/-! # Quotients of finite locally free equivalence relations

Choose an affine neighborhood of each orbit, shrink it to an invariant
open and apply the affine groupoid quotient to the restricted relation.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace AlgebraicCurves.Geometry.Schemes.Proofs.Q1SCH

theorem exists_invariant_affine_cover
    {X R : Scheme.{u}} (s t : R ⟶ X)
    [IsFinite s] [Flat s] [LocallyOfFinitePresentation s]
    [IsFinite t] [Flat t] [LocallyOfFinitePresentation t]
    (hequiv : ∀ T : Scheme.{u},
      _root_.Equivalence fun x y : T ⟶ X => ∃ φ : T ⟶ R, φ ≫ s = x ∧ φ ≫ t = y)
    (haff : ∀ x : X, ∃ U : X.Opens, IsAffineOpen U ∧ ∀ r : R, s r = x → t r ∈ U) :
    ∃ W : X → X.Opens, (∀ x, IsAffineOpen (W x)) ∧ (∀ x, x ∈ W x) ∧ (∀ x,
      s ⁻¹ᵁ W x = t ⁻¹ᵁ W x) := by
  have point (x : X) : ∃ W : X.Opens, IsAffineOpen W ∧ x ∈ W ∧ s ⁻¹ᵁ W = t ⁻¹ᵁ W := by
    obtain ⟨U, affine, contains⟩ := haff x
    have orbit : ∀ y ∈ ({x} : Set X), ∀ r : R, s r = y → t r ∈ U :=
      fun _ e r hr => contains r (hr.trans (Set.mem_singleton_iff.mp e))
    exact (Scheme.exists_invariant_isAffineOpen_of_finite_of_finiteLocallyFree_equivalenceRelation
      s t hequiv (Set.finite_singleton x) affine orbit).imp fun _ h =>
        ⟨h.1, Set.singleton_subset_iff.mp h.2.1, h.2.2.2⟩
  exact ⟨fun x => (point x).choose, fun x => (point x).choose_spec.1,
    fun x => (point x).choose_spec.2.1, fun x => (point x).choose_spec.2.2⟩

section

variable {X R : Scheme.{u}} (s t : R ⟶ X) (W : X.Opens) (hinv : s ⁻¹ᵁ W = t ⁻¹ᵁ W)

/-- Source restricted to the invariant open. -/
noncomputable def sW : (s ⁻¹ᵁ W).toScheme ⟶ W.toScheme := s ∣_ W
/-- Target on the same restricted relation as the source. -/
noncomputable def tW : (s ⁻¹ᵁ W).toScheme ⟶ W.toScheme := (R.isoOfEq hinv).hom ≫ (t ∣_ W)

@[reassoc]
theorem sW_ι : sW s W ≫ W.ι = (s ⁻¹ᵁ W).ι ≫ s := (isPullback_morphismRestrict s W).w

@[reassoc]
theorem tW_ι : tW s t W hinv ≫ W.ι = (s ⁻¹ᵁ W).ι ≫ t :=
  (Category.assoc _ _ _).trans ((congrArg ((R.isoOfEq hinv).hom ≫ ·)
    (isPullback_morphismRestrict t W).w).trans (R.isoOfEq_hom_ι_assoc hinv t))

theorem isPullback_sW : IsPullback (s ⁻¹ᵁ W).ι (sW s W) s W.ι :=
  (isPullback_morphismRestrict s W).flip

theorem isPullback_tW : IsPullback (s ⁻¹ᵁ W).ι (tW s t W hinv) t W.ι := by
  apply IsPullback.flip
  apply IsOpenImmersion.isPullback _ _ _ _ (tW_ι s t W hinv).symm
  rw [Scheme.Opens.opensRange_ι, Scheme.Opens.opensRange_ι, hinv]

scoped instance [IsFinite s] : IsFinite (sW s W) := by
  unfold sW
  infer_instance

scoped instance [Flat s] : Flat (sW s W) := by
  unfold sW
  infer_instance

scoped instance [LocallyOfFinitePresentation s] : LocallyOfFinitePresentation (sW s W) := by
  unfold sW
  infer_instance

theorem tW_finite [IsFinite t] : IsFinite (tW s t W hinv) := by
  unfold tW
  infer_instance

theorem tW_flat [Flat t] : Flat (tW s t W hinv) := by
  unfold tW
  infer_instance

theorem tW_lfp [LocallyOfFinitePresentation t] : LocallyOfFinitePresentation (tW s t W hinv) := by
  unfold tW
  infer_instance

theorem rel_restrict_iff {T : Scheme.{u}} (x y : T ⟶ W.toScheme) :
    (∃ φ : T ⟶ (s ⁻¹ᵁ W).toScheme, φ ≫ sW s W = x ∧ φ ≫ tW s t W hinv = y) ↔
      ∃ ψ : T ⟶ R, ψ ≫ s = x ≫ W.ι ∧ ψ ≫ t = y ≫ W.ι := by
  have H := isPullback_tW s t W hinv
  constructor
  · rintro ⟨r, hx, hy⟩
    refine ⟨r ≫ (s ⁻¹ᵁ W).ι, ?_, ?_⟩
    · rw [Category.assoc, ← sW_ι, ← Category.assoc, hx]
    · rw [Category.assoc, ← tW_ι s t W hinv, ← Category.assoc, hy]
  · rintro ⟨r, hx, hy⟩
    refine ⟨H.lift r y hy, ?_, H.lift_snd _ _ _⟩
    apply (cancel_mono W.ι).mp
    rw [Category.assoc, sW_ι, ← Category.assoc, H.lift_fst, hx]

theorem mono_restrict
    (hmono : ∀ {T : Scheme.{u}} (a b : T ⟶ R), a ≫ s = b ≫ s → a ≫ t = b ≫ t → a = b)
    {T : Scheme.{u}} (a b : T ⟶ (s ⁻¹ᵁ W).toScheme) (h₁ : a ≫ sW s W = b ≫ sW s W)
    (h₂ : a ≫ tW s t W hinv = b ≫ tW s t W hinv) : a = b := by
  have E := isPullback_tW s t W hinv
  refine E.hom_ext ?_ h₂
  apply hmono
  · rw [Category.assoc, Category.assoc, ← sW_ι, ← Category.assoc, h₁, Category.assoc]
  · rw [Category.assoc, Category.assoc, E.w, ← Category.assoc, h₂, Category.assoc]

theorem equivalence_restrict
    (hequiv : ∀ T : Scheme.{u},
      _root_.Equivalence fun x y : T ⟶ X => ∃ φ : T ⟶ R, φ ≫ s = x ∧ φ ≫ t = y)
    (T : Scheme.{u}) :
    _root_.Equivalence fun x y : T ⟶ W.toScheme =>
      ∃ φ : T ⟶ (s ⁻¹ᵁ W).toScheme, φ ≫ sW s W = x ∧ φ ≫ tW s t W hinv = y := by
  have eq := fun x y : T ⟶ W.toScheme => rel_restrict_iff s t W hinv x y
  constructor
  · intro x
    rw [eq]
    exact (hequiv T).refl _
  · intro x y h
    rw [eq] at h ⊢
    exact (hequiv T).symm h
  · intro x y z h k
    rw [eq] at h k ⊢
    exact (hequiv T).trans h k

end

end AlgebraicCurves.Geometry.Schemes.Proofs.Q1SCH

open AlgebraicCurves.Geometry.Schemes.Proofs.Q1SCH
open SchemeTheory.Descent.InvariantAffineDescent.AlgebraicGeometry.Scheme in
theorem _root_.AlgebraicGeometry.Scheme.exists_quotient_of_finiteLocallyFree_equivalenceRelation
    {X R : Scheme.{u}} (s t : R ⟶ X)
    [IsFinite s] [Flat s] [LocallyOfFinitePresentation s]
    [IsFinite t] [Flat t] [LocallyOfFinitePresentation t]
    (hmono : ∀ {T : Scheme.{u}} (a b : T ⟶ R), a ≫ s = b ≫ s → a ≫ t = b ≫ t → a = b)
    (hequiv : ∀ T : Scheme.{u},
      _root_.Equivalence fun x y : T ⟶ X => ∃ φ : T ⟶ R, φ ≫ s = x ∧ φ ≫ t = y)
    (haff : ∀ x : X, ∃ U : X.Opens, IsAffineOpen U ∧ ∀ r : R, s r = x → t r ∈ U) :
    ∃ (Y : Scheme.{u}) (p : X ⟶ Y) (w : s ≫ p = t ≫ p),
      IsFinite p ∧ Flat p ∧ LocallyOfFinitePresentation p ∧ Surjective p ∧
      IsPullback s t p p ∧ Nonempty (IsColimit (Cofork.ofπ p w)) := by
  obtain ⟨W, affine, covers, invariant⟩ := exists_invariant_affine_cover s t hequiv haff
  apply Scheme.exists_quotient_of_forall_exists_quotient_restrict s t W covers invariant
  intro x
  have : IsAffine (W x).toScheme := affine x
  obtain ⟨mono, relation⟩ :=
    equivalenceRelation_restrict
      s t (W x) (invariant x) hmono hequiv
  obtain ⟨Y, _, p, e, finite, flat, lfp, surj, pair, _⟩ :=
    Scheme.exists_affine_quotient_of_finiteLocallyFree_equivalenceRelation
      (s ∣_ W x) ((R.isoOfEq (invariant x)).hom ≫ (t ∣_ W x)) mono relation
  exact ⟨Y, p, e, finite, flat, lfp, surj, pair⟩

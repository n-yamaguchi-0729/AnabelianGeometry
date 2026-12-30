/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.AlgClosed.Basic
public import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
public import Mathlib.AlgebraicGeometry.Morphisms.FormallyUnramified
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.AlgebraicGeometry.Stalk
import Mathlib.AlgebraicGeometry.AffineScheme
import Mathlib.AlgebraicGeometry.Morphisms.IsIso
import Mathlib.Topology.Connected.Clopen
import StacksFrontier.AlgebraicGeometry.Perfect.SupportClosedSubset.EquationsBaseChange

/-!
# Rigidity of scheme morphisms

Equality of morphisms detected by an unramified diagonal, local test schemes, or rational
points over an algebraically closed field.
An open and closed immersion whose image contains a section of a morphism with connected
fibres is an isomorphism.
-/

@[expose] public section

section

open CategoryTheory CategoryTheory.Limits

namespace AlgebraicGeometry

universe u

/-- An open and closed immersion containing a section meets each connected fibre and is
therefore an isomorphism. -/
theorem isIso_of_isOpenImmersion_of_isClosedImmersion_of_section_of_isConnected_fibres
    {X Y Z : Scheme} (p : X ⟶ Y) (hconn : ∀ y : Y, _root_.IsConnected (p.base ⁻¹' {y}))
    (e : Y ⟶ X) (he : e ≫ p = 𝟙 Y)
    (ι : Z ⟶ X) [IsOpenImmersion ι] [IsClosedImmersion ι]
    (hZ : ∃ e₀ : Y ⟶ Z, e₀ ≫ ι = e) :
    IsIso ι := by
  obtain ⟨e₀, he₀⟩ := hZ
  have hsection : e₀ ≫ ι ≫ p = 𝟙 Y := by rw [← Category.assoc, he₀, he]
  have hclopen : IsClopen (Set.range ι) :=
    ⟨ι.isClosedEmbedding.isClosed_range, ι.isOpenEmbedding.isOpen_range⟩
  refine (isIso_iff_isOpenImmersion_and_surjective ι).mpr ⟨inferInstance, ⟨fun x => ?_⟩⟩
  have hs : p (ι (e₀ (p x))) = p x := by
    exact congrArg (fun g : Y ⟶ Y => g (p x)) hsection
  have hsub : p.base ⁻¹' {p x} ⊆ Set.range ι :=
    (hconn (p x)).isPreconnected.subset_isClopen hclopen
      ⟨ι (e₀ (p x)), Set.mem_singleton_iff.mpr hs, ⟨e₀ (p x), rfl⟩⟩
  exact hsub (Set.mem_singleton (p x))

/-- Rational points detect equality of maps from a reduced scheme locally of finite type
over an algebraically closed field to a separated scheme over that field. -/
theorem ext_of_forall_comp_eq_of_isAlgClosed
    {κ : Type u} [Field κ] [IsAlgClosed κ] {X Y : Scheme.{u}}
    (fX : X ⟶ Spec (CommRingCat.of κ)) (fY : Y ⟶ Spec (CommRingCat.of κ))
    [LocallyOfFiniteType fX] [IsReduced X] [IsSeparated fY]
    {f g : X ⟶ Y} (hf : f ≫ fY = fX) (hg : g ≫ fY = fX)
    (h : ∀ x : Spec (CommRingCat.of κ) ⟶ X, x ≫ fX = 𝟙 _ → x ≫ f = x ≫ g) :
    f = g := by
  let _ : JacobsonSpace X := LocallyOfFiniteType.jacobsonSpace fX
  refine ext_of_fromSpecResidueField_eq f g fY (closedPoints X)
    (dense_iff_closure_eq.mpr closure_closedPoints) ?_ (hf.trans hg.symm)
  intro x hx
  have hxClosed : IsClosed ({x} : Set X) := hx
  have hpoint := h (pointOfClosedPoint fX x hxClosed) (pointOfClosedPoint_comp fX x hxClosed)
  exact (cancel_epi (Spec.map (residueFieldIsoBase fX x hxClosed).hom)).mp
    (by simpa only [pointOfClosedPoint, Category.assoc] using hpoint)

/-- Two maps over a separated unramified morphism from a preconnected scheme
are equal if a nonempty test scheme equalizes them. -/
theorem eq_of_comp_eq_of_formallyUnramified_of_preconnectedSpace
    {X Y T Z : Scheme.{u}} (g : X ⟶ Y) [FormallyUnramified g] [LocallyOfFiniteType g]
    [IsSeparated g] [PreconnectedSpace T]
    (u₁ u₂ : T ⟶ X) (hg : u₁ ≫ g = u₂ ≫ g)
    (p : Z ⟶ T) [Nonempty Z] (hp : p ≫ u₁ = p ≫ u₂) : u₁ = u₂ := by
  let pair : T ⟶ pullback g g := pullback.lift u₁ u₂ hg
  let i : pullback pair (pullback.diagonal g) ⟶ T := pullback.fst _ _
  have hiOpen : IsOpenImmersion i :=
    MorphismProperty.pullback_fst (P := @IsOpenImmersion) pair (pullback.diagonal g) inferInstance
  have hiClosed : IsClosedImmersion i :=
    inferInstanceAs (IsClosedImmersion (pullback.fst pair (pullback.diagonal g)))
  have hclopen : IsClopen (Set.range i) :=
    ⟨i.isClosedEmbedding.isClosed_range, i.isOpenEmbedding.isOpen_range⟩
  have hpair : p ≫ pair = (p ≫ u₁) ≫ pullback.diagonal g := by
    apply pullback.hom_ext
    · simp only [pair, Category.assoc, pullback.lift_fst, pullback.diagonal_fst, Category.comp_id]
    · simp only [pair, Category.assoc, pullback.lift_snd, pullback.diagonal_snd,
        Category.comp_id, hp]
  have hne : (Set.range i).Nonempty := by
    obtain ⟨z⟩ := ‹Nonempty Z›
    let q : ↥(pullback pair (pullback.diagonal g)) := pullback.lift p (p ≫ u₁) hpair z
    exact ⟨i q, ⟨q, rfl⟩⟩
  have hiSurj : Surjective i := (surjective_iff i).mpr (Set.range_eq_univ.mp (hclopen.eq_univ hne))
  have : IsIso i := (isIso_iff_isOpenImmersion_and_surjective i).mpr ⟨hiOpen, hiSurj⟩
  have hdiag : i ≫ pair = pullback.snd pair (pullback.diagonal g) ≫ pullback.diagonal g :=
    pullback.condition
  have h₁ := congrArg (fun m => m ≫ pullback.fst g g) hdiag
  have h₂ := congrArg (fun m => m ≫ pullback.snd g g) hdiag
  simp only [pair, Category.assoc, pullback.lift_fst, pullback.lift_snd,
    pullback.diagonal_fst, pullback.diagonal_snd, Category.comp_id] at h₁ h₂
  exact (cancel_epi i).mp (h₁.trans h₂.symm)

/-- A Jacobson space with at most one closed point has at most one point. -/
private theorem subsingleton_of_closedPoints {W : Type u} [TopologicalSpace W] [JacobsonSpace W]
    (h : (closedPoints W).Subsingleton) : Subsingleton W := by
  have hc : IsClosed (closedPoints W) := by
    rcases (closedPoints W).eq_empty_or_nonempty with he | ⟨w, hw⟩
    · rw [he]
      exact isClosed_empty
    · rw [h.eq_singleton_of_mem hw]
      exact mem_closedPoints_iff.mp hw
  rw [← hc.closure_eq, closure_closedPoints] at h
  exact ⟨fun _ _ => h trivial trivial⟩

/-- Test the equations first on closed residue fields and then on the entire
zero scheme, including its nilpotents. The base field can be arbitrary. -/
theorem eq_comp_of_forall_appTop_eq_zero_of_forall_subsingleton
    (k : Type u) [Field k] {Z : Scheme.{u}} (q : Z ⟶ Spec (CommRingCat.of k))
    [LocallyOfFiniteType q] (S : Set Γ(Z, ⊤))
    (e : Spec (CommRingCat.of k) ⟶ Z)
    (hart : ∀ {T : Scheme.{u}} [Subsingleton ↥T] (t : T ⟶ Spec (CommRingCat.of k))
      [LocallyOfFiniteType t] (x : T ⟶ Z), x ≫ q = t → (∀ s ∈ S, x.appTop.hom s = 0) → x = t ≫ e)
    {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) (x : T ⟶ Z) (hx : x ≫ q = t)
    (hs : ∀ s ∈ S, x.appTop.hom s = 0) : x = t ≫ e := by
  let I := Scheme.IdealSheafData.ofIdealTop (X := Z) (Ideal.span S)
  let W := I.subscheme
  let j : W ⟶ Z := I.subschemeι
  have vanish (s : Γ(Z, ⊤)) (h : s ∈ S) : j.appTop.hom s = 0 :=
    Stacks.IdealSheaf.appTop_subschemeι_ofIdealTop_eq_zero _ (Ideal.subset_span h)
  have : JacobsonSpace W := LocallyOfFiniteType.jacobsonSpace (j ≫ q)
  have constant (w : W) (hw : w ∈ closedPoints W) : j w = e (q (j w)) := by
    let r := W.fromSpecResidueField w
    have : IsClosedImmersion r := isClosed_singleton_iff_isClosedImmersion.mp
      (mem_closedPoints_iff.mp hw)
    have eq : r ≫ j = ((r ≫ j) ≫ q) ≫ e := by
      refine hart _ _ rfl fun s h => ?_
      rw [Scheme.Hom.comp_appTop, CommRingCat.hom_comp, RingHom.comp_apply, vanish s h, map_zero]
    let a := IsLocalRing.closedPoint (W.residueField w)
    have ev := congrArg (fun m : Spec (W.residueField w) ⟶ Z => m a) eq
    have h : r a = w := W.fromSpecResidueField_apply w a
    exact (congrArg j h.symm).trans (ev.trans (congrArg (fun v => e (q (j v))) h))
  have : Subsingleton ↥W := subsingleton_of_closedPoints fun u hu v hv =>
    j.isClosedEmbedding.injective ((constant u hu).trans
      ((congrArg e (Subsingleton.elim _ _)).trans (constant v hv).symm))
  have equation := hart (j ≫ q) j rfl vanish
  have incl : j.ker ≤ x.ker := by
    change I.subschemeι.ker ≤ x.ker
    rw [Scheme.IdealSheafData.ker_subschemeι]
    have h : Ideal.span S ≤ RingHom.ker x.appTop.hom :=
      Ideal.span_le.mpr fun s h => RingHom.mem_ker.mpr (hs s h)
    exact Stacks.IdealSheaf.ofIdealTop_le_ker x (Ideal.span S) fun _ h' =>
      RingHom.mem_ker.mp (h h')
  have lifted := congrArg (fun m : W ⟶ Z => IsClosedImmersion.lift j x incl ≫ m) equation
  simpa only [← Category.assoc, IsClosedImmersion.lift_fac, hx] using lifted

end AlgebraicGeometry

end

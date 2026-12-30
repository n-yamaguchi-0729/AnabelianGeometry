/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Morphisms.Integral
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.AlgebraicGeometry.Restrict
public import Mathlib.RingTheory.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.RingTheory.DedekindDomain.Basic
public import Mathlib.Topology.Connected.Clopen
public import Mathlib.Tactic.Choose
public import Nyll.SchemeTheory.Affine.SpecFlatBaseChangeSections

import Nyll.AlgebraicCurves.Geometry.Schemes.Sections.HomBijectiveAppPullback
import Nyll.AlgebraicCurves.Geometry.Schemes.Sections.CompSectionCompEqIsClosedMap
import StacksFrontier.AlgebraicGeometry.ProperGeomConnected.Basic
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic

/-! # Rigidity of a pointed proper factor

An open and closed projection with constant functions contracts into a
section wherever the fibre image fits into an affine chart. The union
of these tubes is closed by separatedness.
-/

@[expose] public section

namespace AlgebraicGeometry
open CategoryTheory CategoryTheory.Limits

universe u

private theorem pointed_constants {k : Type u} [Field k] {X : Scheme.{u}}
    (a : X ⟶ Spec (.of k)) [IsProper a] [IsIntegral X]
    (e : Spec (.of k) ⟶ X) (he : e ≫ a = 𝟙 _) :
    Function.Bijective ((Scheme.ΓSpecIso (.of k)).inv ≫ a.appTop).hom := by
  let j := (Scheme.ΓSpecIso (.of k)).inv ≫ a.appTop
  let r := e.appTop ≫ (Scheme.ΓSpecIso (.of k)).hom
  have : Nonempty (⊤ : X.Opens) := Nonempty.map (fun x : X => ⟨x, trivial⟩) inferInstance
  have : IsDomain Γ(X, ⊤) := IsIntegral.component_integral ⊤
  let : Algebra k Γ(X, ⊤) := j.hom.toAlgebra
  have : Algebra.IsIntegral k Γ(X, ⊤) :=
    ⟨Stacks.AlgebraicGeometry.ProperGeomConnected.isIntegral_toSpecΓ_algebraMap a⟩
  let : Field Γ(X, ⊤) :=
    (isField_of_isIntegral_of_isField' (Field.toIsField k) : IsField Γ(X, ⊤)).toField
  have iden : j ≫ r = 𝟙 _ := by
    dsimp only [j, r]
    rw [Category.assoc, ← Category.assoc a.appTop, ← Scheme.Hom.comp_appTop,
      he, Scheme.Hom.id_appTop, Category.id_comp, Iso.inv_hom_id]
  have left : Function.LeftInverse r.hom j.hom := fun t => ConcreteCategory.congr_hom iden t
  exact ⟨left.injective, fun z => ⟨r.hom z, r.hom.injective (left (r.hom z))⟩⟩

private theorem tube_rigidity {P B Z : Scheme.{u}} [ConnectedSpace B] [Z.IsSeparated]
    (p : P ⟶ B) (e : B ⟶ P) (split : e ≫ p = 𝟙 _)
    (op : IsOpenMap p) (cl : IsClosedMap p)
    (onto : ∀ U : B.Opens, IsAffineOpen U → Function.Surjective (p.app U))
    (f : P ⟶ Z) (b : B) (z : Z) (seed : ∀ w, p w = b → f w = z) :
    f = p ≫ e ≫ f := by
  let g := p ≫ e ≫ f
  let T : Set B := {t | ∃ V : Z.Opens, IsAffineOpen V ∧ ∀ w, p w = t → f w ∈ V}
  have start : b ∈ T := by
    obtain ⟨V, aff, mem, _⟩ := exists_isAffineOpen_mem_and_subset
      (X := Z) (x := z) (U := ⊤) trivial
    exact ⟨V, aff, fun w hw => (seed w hw).symm ▸ mem⟩
  have chart : ∀ t ∈ T, ∃ U : B.Opens, t ∈ U ∧ (U : Set B) ⊆ T ∧
      (p ⁻¹ᵁ U).ι ≫ f = (p ⁻¹ᵁ U).ι ≫ g := by
    rintro t ⟨V, aff, fits⟩
    let W : B.Opens := ⟨(p '' (f ⁻¹ᵁ V : Set P)ᶜ)ᶜ,
      (cl _ (f ⁻¹ᵁ V).is_open'.isClosed_compl).isOpen_compl⟩
    have ht : t ∈ W := fun ⟨w, out, hw⟩ => out (fits w hw)
    obtain ⟨U, hu, mem, sub⟩ := exists_isAffineOpen_mem_and_subset ht
    have inside : p ⁻¹ᵁ U ≤ f ⁻¹ᵁ V := fun w hw =>
      Classical.byContradiction fun bad => sub hw ⟨w, bad, rfl⟩
    refine ⟨U, mem, fun t h => ⟨V, aff, fun w hw => inside (show p w ∈ U from hw.symm ▸ h)⟩,
      eq_on_preimage_of_section p e split onto f g ?_ U hu V aff inside ?_⟩
    · dsimp only [g]
      rw [← Category.assoc, split, Category.id_comp]
    · intro w hw
      refine @inside (e (p w)) ?_
      change (e ≫ p) (p w) ∈ U
      rw [split]
      exact hw
  have openT : IsOpen T := isOpen_iff_forall_mem_open.mpr fun t ht => by
    obtain ⟨U, mem, sub, _⟩ := chart t ht
    exact ⟨U, sub, U.is_open', mem⟩
  let i := equalizer.ι f g
  have closedT : IsClosed T := by
    apply isClosed_of_closure_subset
    have incl : p ⁻¹' closure T ⊆ Set.range i := by
      rw [op.preimage_closure_eq_closure_preimage p.continuous]
      apply closure_minimal _ i.isClosedEmbedding.isClosed_range
      intro w hw
      obtain ⟨U, mem, _, h⟩ := chart (p w) hw
      exact ⟨equalizer.lift _ h ⟨w, mem⟩,
        congrArg (fun m : (p ⁻¹ᵁ U).toScheme ⟶ P => m ⟨w, mem⟩) (equalizer.lift_ι _ h)⟩
    intro t ht
    obtain ⟨V, aff, mem, _⟩ := exists_isAffineOpen_mem_and_subset
      (X := Z) (x := f (e t)) (U := ⊤) trivial
    refine ⟨V, aff, fun w hw => ?_⟩
    obtain ⟨v, rfl⟩ := incl (show p w ∈ closure T from hw.symm ▸ ht)
    change (i ≫ f) v ∈ V
    rw [show i ≫ f = i ≫ g from equalizer.condition f g]
    change f (e (p (i v))) ∈ V
    rw [hw]
    exact mem
  have allT : T = Set.univ := IsClopen.eq_univ ⟨closedT, openT⟩ ⟨b, start⟩
  apply Scheme.hom_ext_of_forall
  intro w
  obtain ⟨U, mem, _, h⟩ := chart (p w) (allT.symm ▸ Set.mem_univ _)
  exact ⟨p ⁻¹ᵁ U, mem, h⟩

theorem exists_eq_snd_comp_of_comp_eq_const_of_isProper
    (k : Type u) [Field k] {X Y Z : Scheme.{u}}
    (fX : X ⟶ Spec (CommRingCat.of k)) [IsProper fX] [IsIntegral X]
    (fY : Y ⟶ Spec (CommRingCat.of k)) (hY : ConnectedSpace Y)
    (fZ : Z ⟶ Spec (CommRingCat.of k)) [IsSeparated fZ]
    (x₀ : Spec (CommRingCat.of k) ⟶ X) (hx₀ : x₀ ≫ fX = 𝟙 _)
    (y₀ : Spec (CommRingCat.of k) ⟶ Y) (hy₀ : y₀ ≫ fY = 𝟙 _)
    (φ : pullback fX fY ⟶ Z) (_hφ : φ ≫ fZ = pullback.fst fX fY ≫ fX)
    (z₀ : Spec (CommRingCat.of k) ⟶ Z)
    (hconst : pullback.lift (𝟙 X) (fX ≫ y₀)
      (by rw [Category.id_comp, Category.assoc, hy₀, Category.comp_id]) ≫ φ = fX ≫ z₀) :
    φ = pullback.snd fX fY ≫ (pullback.lift (fY ≫ x₀) (𝟙 Y)
      (by rw [Category.assoc, hx₀, Category.comp_id, Category.id_comp]) ≫ φ) := by
  have : Z.IsSeparated := by
    rw [Scheme.isSeparated_iff, ← terminal.comp_from fZ]
    infer_instance
  have constants := pointed_constants fX x₀ hx₀
  let p := pullback.snd fX fY
  let o : Spec (.of k) := IsLocalRing.closedPoint k
  refine tube_rigidity p _ (pullback.lift_snd _ _ _) p.isOpenMap p.isClosedMap
    (fun U hu => (Scheme.Hom.bijective_app_of_isPullback_of_bijective_of_isAffineOpen
      fY fX constants p _ (IsPullback.of_hasPullback fX fY).flip U hu).2) φ (y₀ o) (z₀ o) ?_
  let l := pullback.lift (𝟙 X) (fX ≫ y₀)
    (by rw [Category.id_comp, Category.assoc, hy₀, Category.comp_id] :
      (𝟙 X) ≫ fX = (fX ≫ y₀) ≫ fY)
  have sq : IsPullback l fX p y₀ := by
    refine IsPullback.of_right (h₁₂ := pullback.fst fX fY) (h₂₂ := fY) ?_
      (pullback.lift_snd _ _ _) (IsPullback.of_hasPullback fX fY)
    rw [show l ≫ pullback.fst fX fY = 𝟙 X from pullback.lift_fst _ _ _, hy₀]
    exact IsPullback.id_horiz fX
  intro w hw
  have hit : w ∈ l '' (Set.univ : Set X) := by
    change w ∈ l '' (fX ⁻¹' Set.univ)
    rw [Scheme.image_preimage_eq_of_isPullback sq.flip,
      Set.image_univ]
    exact ⟨o, hw.symm⟩
  obtain ⟨x, _, rfl⟩ := hit
  exact (congrArg (fun m : X ⟶ Z => m x) hconst).trans
    (congrArg (fun a => z₀ a) (Subsingleton.elim (fX x) o))

end AlgebraicGeometry

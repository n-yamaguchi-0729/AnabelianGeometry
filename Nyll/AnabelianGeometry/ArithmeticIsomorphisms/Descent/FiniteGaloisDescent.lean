/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.Descent.GaloisCechDescent
public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import Nyll.EtaleFundamentalGroups.GaloisCovers.FieldCoverQuotient
public import Nyll.EtaleFundamentalGroups.GeometricFiber.ArithmeticSurjective
public import Nyll.EtaleFundamentalGroups.GeometricFiber.CoefficientBaseChangeIso
import Nyll.EtaleFundamentalGroups.GaloisCovers.ConnectedBaseChange

/-! # Actual descent over a finite Galois field extension

The scalar extension is the literal pullback of the field-spectrum cover.
The cover stays connected, so the connected base change theorem identifies
its deck transformations with the automorphisms of the field extension.
Equivariance of a specified scalar-extended isomorphism then supplies its
Cech equality and constructs an isomorphism over the original field.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.PreGaloisCategory
open AlgebraicGeometry AlgebraicGeometry.FiniteEtale

namespace AnabelianGeometry.ArithmeticIsomorphisms

universe u

variable (k L : Type u) [Field k] [Field L] [Algebra k L]
  [FiniteDimensional k L] [_root_.IsGalois k L]

/-- Pull back the actual spectrum automorphism attached to a field automorphism.
The base-change scheme uses the native finite-etale pullback order. -/
def finiteGaloisBaseChangeAut {X : Scheme.{u}} (f : X ⟶ Spec (.of k))
    (σ : Gal(L/k)) : Aut ((FiniteEtale.pullback f).obj (FiniteEtale.mk (ξ k L))) :=
  (FiniteEtale.pullback f).mapAut (FiniteEtale.mk (ξ k L))
    (MulOpposite.unop (EtaleFundamentalGroups.fieldGaloisToFiniteEtaleAutOpMulEquiv k L σ))

/-- The deck map constructed by the finite-etale pullback functor is the
literal coefficient-base-change automorphism used by the geometric API. -/
theorem finiteGaloisBaseChangeAut_hom_eq_coefficientBaseChangeIso_hom
    {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) (σ : Gal(L/k)) :
    (finiteGaloisBaseChangeAut k L f σ).asIso.hom.left =
      (coefficientBaseChangeIso k L f σ).hom := by
  apply pullback.hom_ext
  · refine Eq.trans ?_ (coefficientBaseChangeIso_hom_fst k L f σ).symm
    exact pullback.lift_fst _ _ _
  · refine Eq.trans ?_ (coefficientBaseChangeIso_hom_snd k L f σ).symm
    exact pullback.lift_snd _ _ _

/-- A specified equivariant isomorphism after finite Galois scalar extension
descends to an actual isomorphism over the original field. The deck actions,
their exhaustiveness, and the effective descent are all constructed here. -/
theorem exists_schemeIso_of_finiteGalois_equivariant
    {X Y : Scheme.{u}}
    (fX : X ⟶ Spec (.of k)) (fY : Y ⟶ Spec (.of k))
    [GeometricallyConnected fX]
    {Ω : Type u} [Field Ω] [IsSepClosed Ω] (xi : Spec (.of Ω) ⟶ X)
    (i : pullback (ξ k L) fX ≅ pullback (ξ k L) fY)
    (hi : i.hom ≫ pullback.fst (ξ k L) fY = pullback.fst (ξ k L) fX)
    (hequiv : ∀ σ : Gal(L/k),
      (finiteGaloisBaseChangeAut k L fX σ).asIso.hom.left ≫ i.hom =
        i.hom ≫ (finiteGaloisBaseChangeAut k L fY σ).asIso.hom.left) :
    ∃ I : X ≅ Y, I.hom ≫ fY = fX ∧
      pullback.snd (ξ k L) fX ≫ I.hom = i.hom ≫ pullback.snd (ξ k L) fY := by
  have : ConnectedSpace X := GeometricallyConnected.connectedSpace_of_subsingleton fX
  have : Surjective (ξ k L) :=
    ⟨fun z => ⟨IsLocalRing.closedPoint L, Subsingleton.elim _ _⟩⟩
  let V := FiniteEtale.mk (ξ k L)
  let W := (FiniteEtale.pullback fX).obj V
  have : IsGalois V := EtaleFundamentalGroups.fieldFiniteEtaleCover_isGalois k L
  have conn : ∀ Z : FiniteEtale _, IsConnected Z →
      IsConnected ((FiniteEtale.pullback fX).obj Z) :=
    ((autHomOfCompIso_surjective_tfae (fiber (xi ≫ fX)) (fiber xi)
      (FiniteEtale.pullback fX) (pullbackFiberIso fX xi)).out 1 3).mp
        (fundamentalGroupHom_surjective_of_geometricallyConnected fX xi)
  have : IsConnected W := conn V inferInstance
  obtain ⟨hGalois, _, deck⟩ :=
    EtaleFundamentalGroups.isGalois_pullback_and_bijective_mapAut_of_isConnected fX V
  let e : W.left ⟶ Y := i.hom ≫ pullback.snd (ξ k L) fY
  have hdeck (τ : Aut W) : τ.asIso.hom.left ≫ e = e := by
    obtain ⟨ρ, rfl⟩ := deck τ
    obtain ⟨σ, hσ⟩ :=
      (EtaleFundamentalGroups.fieldGaloisToFiniteEtaleAutOpMulEquiv k L).surjective
        (MulOpposite.op ρ)
    have hρ : finiteGaloisBaseChangeAut k L fX σ = (FiniteEtale.pullback fX).mapAut V ρ := by
      exact congrArg (fun a => (FiniteEtale.pullback fX).mapAut V (MulOpposite.unop a)) hσ
    rw [← hρ]
    change (finiteGaloisBaseChangeAut k L fX σ).asIso.hom.left ≫
      i.hom ≫ pullback.snd (ξ k L) fY = i.hom ≫ pullback.snd (ξ k L) fY
    erw [← Category.assoc, hequiv σ, Category.assoc,
      finiteGaloisBaseChangeAut_hom_eq_coefficientBaseChangeIso_hom]
    exact congrArg (i.hom ≫ ·) (coefficientBaseChangeIso_hom_snd k L fY σ)
  have hc := cech_eq_of_deck_invariant W e hdeck
  have hw : ∀ {Z : Scheme.{u}} (g₁ g₂ : Z ⟶ W.left),
      g₁ ≫ W.hom = g₂ ≫ W.hom → g₁ ≫ e = g₂ ≫ e := by
    intro Z g₁ g₂ hg
    have h := congrArg (fun b => pullback.lift g₁ g₂ hg ≫ b) hc
    simpa only [← Category.assoc, pullback.lift_fst, pullback.lift_snd] using h
  have : EffectiveEpi W.hom :=
    inferInstanceAs (EffectiveEpi (pullback.snd (ξ k L) fX))
  let a : X ⟶ Y := EffectiveEpi.desc W.hom e hw
  have ha : pullback.snd (ξ k L) fX ≫ a = e := EffectiveEpi.fac W.hom e hw
  have hf : a ≫ fY = fX := by
    apply (cancel_epi (pullback.snd (ξ k L) fX)).1
    rw [← Category.assoc, ha]
    change (i.hom ≫ pullback.snd (ξ k L) fY) ≫ fY =
      pullback.snd (ξ k L) fX ≫ fX
    rw [Category.assoc, ← pullback.condition, ← Category.assoc, hi]
    exact pullback.condition
  have hsquare : IsPullback i.hom (pullback.snd (ξ k L) fX)
      (pullback.snd (ξ k L) fY) a := by
    apply IsPullback.of_right (h₁₁ := i.hom)
      (h₁₂ := pullback.fst (ξ k L) fY) ?_ ha.symm
      (IsPullback.of_hasPullback (ξ k L) fY)
    rw [hi, hf]
    exact IsPullback.of_hasPullback (ξ k L) fX
  have : IsIso a := MorphismProperty.of_isPullback_of_descendsAlong
    (P := MorphismProperty.isomorphisms Scheme.{u})
    (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact) hsquare
    ⟨⟨inferInstance, inferInstance⟩, inferInstance⟩ inferInstance
  exact ⟨asIso a, hf, ha⟩

end AnabelianGeometry.ArithmeticIsomorphisms

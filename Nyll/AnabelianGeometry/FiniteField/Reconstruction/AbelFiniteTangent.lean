/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.Noetherian
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelNonzeroTangent
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelTangentEquivalence

/-! # Finiteness of rational points with trivial tangent spaces -/

public section

universe u

open CategoryTheory NeronModelInfra AlgebraicCurve.Constructible
open AlgebraicGeometry.RelPicard
open AlgebraicGeometry.Scheme.TwoAffineOpenCover

namespace AlgebraicGeometry.PointFibre

variable {K : Type u} [Field K] {X : Scheme.{u}} (s : X ⟶ Spec (.of K))

private theorem nonzero_lift {A : Type u} [CommRing A] [Algebra K A]
    (e : A →ₐ[K] K) (h : Nontrivial (RingHom.ker e.toRingHom).Cotangent) :
    ∃ z : AffineLifts e, ∃ a : A, (z.val a).snd ≠ 0 := by
  let I := RingHom.ker e.toRingHom
  obtain ⟨v, hv⟩ := exists_ne (0 : I.Cotangent)
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_ne_zero K hv
  obtain ⟨z, ⟨hz, he⟩, _⟩ :=
    AlgHom.existsUnique_lift_trivSqZeroExt_of_cotangent_linearMap e f
  obtain ⟨a, rfl⟩ := I.toCotangent_surjective v
  exact ⟨⟨z, hz⟩, a.val, fun h₀ => hf ((he a).symm.trans h₀)⟩

variable [IsLocallyNoetherian X]

private theorem finite_on_affine {U : X.Opens} (hu : IsAffineOpen U)
    (h : ∀ (x : SchemeHomOver (𝟙 (Spec (.of K))) s) (v : TangentPoints s x.val K),
      v.val = SquareZero.toBase K K ≫ x.val) :
    Finite {x : SchemeHomOver (𝟙 (Spec (.of K))) s // ⊤ ≤ x.val ⁻¹ᵁ U} := by
  let Z := {x : SchemeHomOver (𝟙 (Spec (.of K))) s // ⊤ ≤ x.val ⁻¹ᵁ U}
  let := algebraOfHom s U
  have : IsNoetherianRing Γ(X, U) := IsLocallyNoetherian.component_noetherian ⟨U, hu⟩
  let e : Z → Γ(X, U) →ₐ[K] K :=
    fun x => affineMarkedSectionEvaluation s x.val.val x.val.property U x.property
  have sep (x y : Z) (hne : x ≠ y) : ∃ a, e x a ≠ e y a := by
    by_contra! eq
    have hxy : CommRingCat.ofHom (e x).toRingHom = CommRingCat.ofHom (e y).toRingHom :=
      CommRingCat.hom_ext (RingHom.ext eq)
    apply hne
    apply Subtype.ext
    apply Subtype.ext
    exact (hu.fromSpec_coordinates x.val.val x.property).symm.trans
      ((congrArg (fun a => Spec.map a ≫ hu.fromSpec) hxy).trans
        (hu.fromSpec_coordinates y.val.val y.property))
  by_contra hfin
  have : Infinite Z := ⟨hfin⟩
  obtain ⟨x, ht⟩ := exists_nontrivial_cotangent e sep
  obtain ⟨z, a, ha⟩ := nonzero_lift (e x) ht
  obtain ⟨v, hv⟩ := (tangentCoordinates_bijective x.val hu x.property).2 z
  have he : v = tangentConstant x.val := Subtype.ext (h x.val v)
  rw [he] at hv
  apply ha
  rw [← hv]
  exact tangentCoordinates_constant x.val hu x.property a

/-- An infinite set of rational points of a quasi-compact locally Noetherian
scheme has at least one point with a nonconstant dual-number lift. -/
theorem finite_of_trivial_tangents [CompactSpace X]
    (h : ∀ (x : SchemeHomOver (𝟙 (Spec (.of K))) s) (v : TangentPoints s x.val K),
      v.val = SquareZero.toBase K K ≫ x.val) :
    Finite (SchemeHomOver (𝟙 (Spec (.of K))) s) := by
  classical
  let 𝒰 : X.OpenCover := X.affineCover.finiteSubcover
  let Z (i : 𝒰.I₀) :=
    {x : SchemeHomOver (𝟙 (Spec (.of K))) s // ⊤ ≤ x.val ⁻¹ᵁ (𝒰.f i).opensRange}
  have (i : 𝒰.I₀) : Finite (Z i) := finite_on_affine s (isAffineOpen_opensRange (𝒰.f i)) h
  apply Finite.of_surjective (fun z : Σ i, Z i => z.2.val)
  intro x
  let z : Spec (.of K) := IsLocalRing.closedPoint K
  let i := 𝒰.idx (x.val z)
  refine ⟨⟨i, x, ?_⟩, rfl⟩
  intro a _
  change x.val a ∈ (𝒰.f i).opensRange
  rw [Subsingleton.elim a z]
  exact 𝒰.covers (x.val z)

end AlgebraicGeometry.PointFibre

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.RingTheory.LocalRing.ResidueField.Defs
public import Nyll.SchemeTheory.RingTheory.Henselian.AlgHomLiftIsSmoothAt
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import Mathlib.RingTheory.Etale.Basic
import StacksFrontier.RingTheory.Etale.LiftSmoothMap
import Mathlib.AlgebraicGeometry.GammaSpecAdjunction
import Nyll.SchemeTheory.Etale.ClosedNeighborhoodLift
import StacksFrontier.RingTheory.Henselian.SmoothResidueLift

/-!
# A smooth section through a specified residue point

The residue equation from the Stacks algebraic lifting theorem is retained
when the lifted algebra map is transported back to the original scheme.
-/

@[expose] public section

open IsLocalRing CategoryTheory

universe u

namespace AlgebraicGeometry.Smooth

private theorem lift_on_spectrum {R : Type u} [CommRing R] [HenselianLocalRing R]
    (S : Type u) [CommRing S] (p : Spec (.of S) ⟶ Spec (.of R)) [Smooth p]
    (y : Spec (.of (ResidueField R)) ⟶ Spec (.of S))
    (hy : y ≫ p = Spec.algebraMap R (ResidueField R)) :
    ∃ t : Spec (.of R) ⟶ Spec (.of S), t ≫ p = 𝟙 _ ∧
      Spec.algebraMap R (ResidueField R) ≫ t = y := by
  let : Algebra R S := (Spec.preimage p).hom.toAlgebra
  have e : Spec.algebraMap R S = p := Spec.map_preimage p
  have hs : Smooth (Spec.map (Spec.preimage p)) := by rw [Spec.map_preimage]; infer_instance
  have : Algebra.Smooth R S := (HasRingHomProperty.Spec_iff (P := @Smooth)).mp hs
  let z := Spec.homEquivAlgHom (R := R) (A := S) (B := ResidueField R)
    ⟨y, by rw [e, hy]⟩
  obtain ⟨σ, hσ⟩ := HenselianLocalRing.exists_algHom_residue_of_smooth z
  refine ⟨Spec.map (CommRingCat.ofHom σ.toRingHom), ?_, ?_⟩
  · rw [← e]
    change Spec.map _ ≫ Spec.map (CommRingCat.ofHom (algebraMap R S)) = _
    rw [← Spec.map_comp, ← Spec.map_id]
    apply congrArg Spec.map
    ext r
    exact σ.commutes r
  · apply (Spec.preimage_inj _ _).mp
    change Spec.preimage (Spec.map (CommRingCat.ofHom (algebraMap R (ResidueField R))) ≫
      Spec.map (CommRingCat.ofHom σ.toRingHom)) = Spec.preimage y
    rw [Spec.preimage_comp, Spec.preimage_map, Spec.preimage_map]
    ext s
    exact hσ s

/-- A smooth morphism over a Henselian local ring admits a section
whose restriction is the given rational point of the closed fibre. -/
theorem exists_comp_eq_id_and_specMap_comp_eq_of_henselianLocalRing
    {R : Type u} [CommRing R] [HenselianLocalRing R] {X : Scheme.{u}}
    (f : X ⟶ Spec (CommRingCat.of R)) [Smooth f]
    (x₀ : Spec (CommRingCat.of (IsLocalRing.ResidueField R)) ⟶ X)
    (hx₀ : x₀ ≫ f =
      Spec.map (CommRingCat.ofHom (algebraMap R (IsLocalRing.ResidueField R)))) :
    ∃ s : Spec (CommRingCat.of R) ⟶ X, s ≫ f = 𝟙 _ ∧
      Spec.map (CommRingCat.ofHom (algebraMap R (IsLocalRing.ResidueField R))) ≫ s = x₀ := by
  obtain ⟨i, y, hy⟩ := Etale.exists_affineCover_factor x₀
  let U := X.affineCover.X i
  have : IsAffine U := inferInstanceAs (IsAffine (Spec _))
  let j := U.isoSpec.inv ≫ X.affineCover.f i
  have hj : IsOpenImmersion j := by dsimp only [j]; infer_instance
  have fact : (y ≫ U.isoSpec.hom) ≫ j = x₀ := by
    dsimp only [j]
    rw [Category.assoc, Iso.hom_inv_id_assoc, hy]
  have smooth : Smooth (j ≫ f) := by unfold j; infer_instance
  obtain ⟨t, ht, ht₀⟩ := @lift_on_spectrum R _ _ Γ(U, ⊤) _ (j ≫ f) smooth
    (y ≫ U.isoSpec.hom)
    (by erw [← Category.assoc, fact]; exact hx₀)
  refine ⟨t ≫ j, (Category.assoc _ _ _).trans ht, ?_⟩
  exact (Category.assoc _ t j).symm.trans ((congrArg (· ≫ j) ht₀).trans fact)

end AlgebraicGeometry.Smooth

namespace AlgebraicGeometry

/-- A smooth residue point has a section after an étale extension that
does not change the residue field. Use a single affine chart and the
Stacks lifting theorem for the maximal ideal. -/
theorem exists_etale_nhd_section_of_smooth
    {R : Type u} [CommRing R] [IsLocalRing R]
    {U : Scheme.{u}} (f : U ⟶ Spec (CommRingCat.of R)) [Smooth f]
    (x : Spec (CommRingCat.of (IsLocalRing.ResidueField R)) ⟶ U)
    (hx : x ≫ f = Spec.map (CommRingCat.ofHom (IsLocalRing.residue R))) :
    ∃ (E : Type u) (_ : CommRing E) (_ : Algebra R E) (_ : Algebra.Etale R E) (𝔫 : Ideal E) (_ :
      𝔫.IsMaximal)
      (h𝔫 : IsLocalRing.maximalIdeal R ≤ 𝔫.comap (algebraMap R E))
      (_ : ∀ e : E, ∃ r : R, e - algebraMap R E r ∈ 𝔫)
      (τ : Spec (CommRingCat.of E) ⟶ U),
      τ ≫ f = Spec.map (CommRingCat.ofHom (algebraMap R E)) ∧
      Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk 𝔫)) ≫ τ =
        Spec.map (CommRingCat.ofHom (Ideal.quotientMap 𝔫 (algebraMap R E) h𝔫)) ≫ x := by
  obtain ⟨i, y, hy⟩ := Etale.exists_affineCover_factor x
  let A := U.affineCover.X i
  have : IsAffine A := inferInstanceAs (IsAffine (Spec _))
  let B := Γ(A, ⊤)
  let j : Spec B ⟶ U := A.isoSpec.inv ≫ U.affineCover.f i
  have : IsOpenImmersion j := by dsimp only [j]; infer_instance
  let z := y ≫ A.isoSpec.hom
  have point : z ≫ j = x := by
    dsimp only [z, j]
    rw [Category.assoc, Iso.hom_inv_id_assoc, hy]
  let : Algebra R B := (Spec.preimage (j ≫ f)).hom.toAlgebra
  have chart : Spec.algebraMap R B = j ≫ f := Spec.map_preimage _
  have : Smooth (Spec.algebraMap R B) := by rw [chart]; infer_instance
  have : Algebra.Smooth R B :=
    (HasRingHomProperty.Spec_iff (P := @Smooth) (φ := CommRingCat.ofHom (algebraMap R B))).mp
      (inferInstanceAs (Smooth (Spec.algebraMap R B)))
  let I := maximalIdeal R
  let a : B →ₐ[R] R ⧸ I := Spec.homEquivAlgHom (R := R) (A := B) (B := R ⧸ I)
    ⟨z, by erw [chart, ← Category.assoc, point]; exact hx⟩
  obtain ⟨E, _, _, et, bij, b, compat⟩ := exists_etale_lift_of_smooth I a
  let J := I.map (algebraMap R E)
  let q := Ideal.quotientMap J (algebraMap R E) (Ideal.le_comap_map : I ≤ _)
  have field : IsField (E ⧸ J) :=
    (RingEquiv.ofBijective q bij).symm.isField (Field.toIsField (ResidueField R))
  let k := Spec.map (CommRingCat.ofHom b.toRingHom)
  refine ⟨E, inferInstance, inferInstance, et, J, Ideal.Quotient.maximal_of_isField J field,
    Ideal.le_comap_map,
    ?_, k ≫ j, ?_, ?_⟩
  · intro e
    obtain ⟨r, hr⟩ := bij.surjective (Ideal.Quotient.mk J e)
    obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective r
    exact ⟨t, Ideal.Quotient.eq.mp hr.symm⟩
  · rw [Category.assoc, ← chart]
    change Spec.map _ ≫ Spec.map (CommRingCat.ofHom (algebraMap R B)) = _
    rw [← Spec.map_comp]
    apply congrArg Spec.map
    ext r
    exact b.commutes r
  · have square : Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J)) ≫ k =
        Spec.map (CommRingCat.ofHom q) ≫ z := by
      dsimp only [k]
      erw [← Spec.map_comp, ← Spec.map_preimage z, ← Spec.map_comp]
      apply congrArg Spec.map
      exact CommRingCat.hom_ext compat.symm
    erw [← Category.assoc, square, Category.assoc, point]

end AlgebraicGeometry

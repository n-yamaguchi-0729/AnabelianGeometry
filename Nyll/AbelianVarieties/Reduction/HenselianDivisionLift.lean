/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AbelianVarieties.Tate.FiniteTorsion
public import Nyll.AlgebraicCurves.Geometry.Schemes.Smooth.SectionCompEqSmooth

/-! # Henselian lifting of a prescribed division point -/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra

namespace GoodReductionJacobian.RelativeGroupLaw

universe u

/-- A division point of a section in the closed fibre lifts through
multiplication by an integer invertible in the Henselian base. -/
theorem exists_division_section_of_prescribed_residue
    {R : Type u} [CommRing R] [HenselianLocalRing R]
    {A : Scheme.{u}} {f : A ⟶ Spec (.of R)} [IsProper f] [Smooth f]
    (G : RelativeGroupLaw R f) (hc : G.IsCommutative)
    (n : ℕ) (hn : IsUnit (n : R))
    (x : SchemeHomOver (𝟙 (Spec (.of R))) f)
    (a : Spec (.of (IsLocalRing.ResidueField R)) ⟶ A)
    (ha : a ≫ G.schemeNsmul n =
      Spec.map (CommRingCat.ofHom (IsLocalRing.residue R)) ≫ x.1) :
    ∃ y : SchemeHomOver (𝟙 (Spec (.of R))) f,
      y.1 ≫ G.schemeNsmul n = x.1 ∧
        Spec.map (CommRingCat.ofHom (IsLocalRing.residue R)) ≫ y.1 = a := by
  let m := G.schemeNsmul n
  let : IsFiniteEtale m := G.isFiniteEtale_schemeNsmul_of_isUnit hc n hn
  let r := Spec.map (CommRingCat.ofHom (IsLocalRing.residue R))
  let p := pullback.snd m x.1
  let t := pullback.lift a r ha
  have ht : t ≫ p = r := pullback.lift_snd _ _ _
  have : Etale p := inferInstanceAs (Etale (pullback.snd m x.1))
  obtain ⟨s, hs, ht'⟩ := exists_section_comp_eq_of_smooth_of_henselianLocalRing p t ht
  let y := s ≫ pullback.fst m x.1
  have hmul : y ≫ m = x.1 := by
    change (s ≫ pullback.fst m x.1) ≫ m = x.1
    rw [Category.assoc, pullback.condition, ← Category.assoc, hs, Category.id_comp]
  have hy : y ≫ f = 𝟙 _ := by
    rw [← G.schemeNsmul_over n, ← Category.assoc, hmul]
    exact x.2
  exact ⟨⟨y, hy⟩, hmul, by
    change r ≫ s ≫ pullback.fst m x.1 = a
    rw [← Category.assoc, ht']
    exact pullback.lift_fst _ _ _⟩

end GoodReductionJacobian.RelativeGroupLaw

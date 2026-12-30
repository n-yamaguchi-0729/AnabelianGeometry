module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AnabelianGeometry.WeightFiltration.CyclicCovers.FiniteGaloisCuspRadicals
public import Nyll.AnabelianGeometry.KummerTheory.CyclicCoverProjectiveLabels
public import Nyll.AnabelianGeometry.GeometricFundamentalGroup.OpenCurves.FiniteRationalModelBaseChange
public import Nyll.AnabelianGeometry.ProjectiveLine.ConfigurationScalarExtension

/-!
# Roots of the actual scalar-extended cusp labels

The same finite Galois enlargement supplies every root of unity required
by the cyclic construction and a root of each finite cusp's original affine
coordinate after scalar extension.
-/

public section

noncomputable section

open AnabelianGeometry.ProjectiveLine AnabelianGeometry.KummerTheory
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.ProjSpace
open AlgebraicGeometry.SmoothProperCurve AnabelianGeometry.GeometricFundamentalGroup

namespace AnabelianGeometry.WeightFiltration

attribute [local instance] MvPolynomial.gradedAlgebra

/-- Enlarge the finite constants so that both original scalar-extended
configurations have all the coordinate roots required by the cyclic cover. -/
theorem exists_finiteGalois_configurationRadicals
    (k κ : Type) [Field k] [Field κ] [Algebra k κ] [IsGalois k κ] [IsAlgClosed κ]
    (E : FiniteGaloisIntermediateField k κ)
    (s t : Finset (Projectivization E (E × E)))
    (m : ℕ) [NeZero m] [HasEnoughRootsOfUnity κ m] :
    ∃ (L : FiniteGaloisIntermediateField k κ) (hEL : E ≤ L),
      let i := IntermediateField.inclusion ((FiniteGaloisIntermediateField.le_iff E L).mp hEL)
      let _A : Algebra E L := i.toRingHom.toAlgebra
      let sL := configurationScalarExtension E L s
      let tL := configurationScalarExtension E L t
      HasEnoughRootsOfUnity L m ∧
      (∀ z : κ, z ^ m = 1 → z ∈ L.toIntermediateField) ∧
      ∀ x : Projectivization L (L × L),
        x ∈ sL ∨ x ∈ tL → x.rep.2 ≠ 0 → ∃ z : L, z ^ m = x.rep.1 / x.rep.2 := by
  classical
  let S := (s ∪ t).image (fun x : Projectivization E (E × E) => x.rep.1 / x.rep.2)
  obtain ⟨L, hEL, hEnough, hμ, hRoots⟩ :=
    exists_finiteGalois_cuspCoordinateRadicals k κ E S m
  refine ⟨L, hEL, ?_⟩
  intro i A sL tL
  refine ⟨hEnough, hμ, ?_⟩
  intro x hx hx₂
  have hpreimage : ∃ y ∈ s ∪ t, projectiveFieldMap (algebraMap E L) y = x := by
    rcases hx with hs | ht
    · obtain ⟨y, hy, hmap⟩ := Finset.mem_map.mp hs
      exact ⟨y, Finset.mem_union.mpr (Or.inl hy), hmap⟩
    · obtain ⟨y, hy, hmap⟩ := Finset.mem_map.mp ht
      exact ⟨y, Finset.mem_union.mpr (Or.inr hy), hmap⟩
  obtain ⟨y, hy, hmap⟩ := hpreimage
  rcases eq_infinityPoint_or_exists_affinePoint y with hinf | ⟨a, ha⟩
  · have hxinf : x = infinityPoint := by
      rw [← hmap, hinf, projectiveFieldMap_infinityPoint]
    exact (hx₂ (cyclicLabel_rep_of_infinityPoint x hxinf)).elim
  · have hxaff : x = affinePoint (i a) := by
      calc
        x = projectiveFieldMap (algebraMap E L) y := hmap.symm
        _ = projectiveFieldMap (algebraMap E L) (affinePoint a) :=
          congrArg (projectiveFieldMap (algebraMap E L)) ha
        _ = affinePoint (i a) := projectiveFieldMap_affinePoint (algebraMap E L) a
    have hycoord := (cyclicLabel_rep_of_affinePoint y a ha).2
    have hxcoord := (cyclicLabel_rep_of_affinePoint x (i a) hxaff).2
    have haS : a ∈ S := Finset.mem_image.mpr ⟨y, hy, hycoord⟩
    obtain ⟨z, hz⟩ := hRoots a haS
    exact ⟨z, hz.trans hxcoord.symm⟩

/-- The two original curve models extend over the very same field supplying
their normalized cyclic cusp roots, with their actual coefficient squares. -/
theorem exists_finiteGalois_rationalModelRadicalExtension
    (k κ : Type) [Field k] [Field κ] [Algebra k κ] [IsGalois k κ] [IsAlgClosed κ]
    (E : FiniteGaloisIntermediateField k κ)
    (s t : Finset (Projectivization E (E × E)))
    (m : ℕ) [NeZero m] [HasEnoughRootsOfUnity κ m]
    {X Y : Scheme} (f : X ⟶ Spec (.of k)) (g : Y ⟶ Spec (.of k))
    (J : pullback (specMap k E) f ≅ (rationalConfigurationOpen s : Scheme))
    (K : pullback (specMap k E) g ≅ (rationalConfigurationOpen t : Scheme))
    (hJ : J.hom ≫ ((rationalConfigurationOpen s).ι ≫ π E 1) =
      pullback.fst (specMap k E) f)
    (hK : K.hom ≫ ((rationalConfigurationOpen t).ι ≫ π E 1) =
      pullback.fst (specMap k E) g) :
    ∃ (L : FiniteGaloisIntermediateField k κ) (hEL : E ≤ L),
      let i := IntermediateField.inclusion ((FiniteGaloisIntermediateField.le_iff E L).mp hEL)
      let _A : Algebra E L := i.toRingHom.toAlgebra
      let sL := configurationScalarExtension E L s
      let tL := configurationScalarExtension E L t
      HasEnoughRootsOfUnity L m ∧
      (∀ z : κ, z ^ m = 1 → z ∈ L.toIntermediateField) ∧
      (∀ x : Projectivization L (L × L),
        x ∈ sL ∨ x ∈ tL → x.rep.2 ≠ 0 → ∃ z : L, z ^ m = x.rep.1 / x.rep.2) ∧
      ∃ (JL : pullback (specMap k L) f ≅ (rationalConfigurationOpen sL : Scheme))
        (KL : pullback (specMap k L) g ≅ (rationalConfigurationOpen tL : Scheme)),
        JL.hom ≫ ((rationalConfigurationOpen sL).ι ≫ π L 1) =
          pullback.fst (specMap k L) f ∧
        KL.hom ≫ ((rationalConfigurationOpen tL).ι ≫ π L 1) =
          pullback.fst (specMap k L) g := by
  obtain ⟨L, hEL, hEnough, hμ, hRoots⟩ :=
    exists_finiteGalois_configurationRadicals k κ E s t m
  refine ⟨L, hEL, ?_⟩
  intro i A sL tL
  let _ : IsScalarTower k E L :=
    IsScalarTower.of_algebraMap_eq (fun a => (i.commutes a).symm)
  exact ⟨hEnough, hμ, hRoots, rationalModelScalarExtensionIso k E L f s J hJ,
    rationalModelScalarExtensionIso k E L g t K hK,
    rationalModelScalarExtensionIso_hom_comp_base k E L f s J hJ,
    rationalModelScalarExtensionIso_hom_comp_base k E L g t K hK⟩

end AnabelianGeometry.WeightFiltration

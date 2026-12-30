/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.GeometricFundamentalGroup.ProperCurves.AuxiliaryJacobianMark
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.CompletedFiniteEtaleBoundary
public import Nyll.AlgebraicCurves.Geometry.Curves.GeometricFibreGenus
public import Nyll.AlgebraicCurves.Geometry.Curves.GeometricOpenFibreGenus

/-!
# Genus on the original closed fibre of a completed model

Use a section of the smooth proper family independently of the marked
boundary. The generic and special genera are computed in exactly the
coefficient presentations used for arithmetic specialization.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicCurve
open AlgebraicGeometry.SmoothProperCurve NeronModelInfra IsLocalRing
open AnabelianGeometry.GeometricFundamentalGroup

namespace AnabelianGeometry.WeightFiltration

/-- The auxiliary section exists even when the prescribed boundary is empty. -/
theorem nonempty_section_of_completedSmoothProper
    (R : Type) [CommRing R] [HenselianLocalRing R] [IsAlgClosed (ResidueField R)]
    {C : Scheme} (c : C ⟶ Spec (.of R)) [IsProper c]
    [SmoothOfRelativeDimension 1 c] [GeometricallyConnected c] :
    Nonempty (SchemeHomOver (𝟙 (Spec (.of R))) c) := by
  have : Smooth c := SmoothOfRelativeDimension.smooth 1 c
  obtain ⟨B, hB, hEt⟩ := exists_finiteEtale_auxiliaryMark_of_smoothProper R c
  obtain ⟨T, _, m, hm, _, _, hn⟩ := exists_finiteEtaleBoundarySections_of_strictHenselian c B
  obtain ⟨i⟩ := hn.mpr hB
  exact ⟨⟨m i, hm i⟩⟩

/-- The geometric generic function field has the same genus as the
original residue curve in the given completed coefficient square. -/
theorem genusFF_eq_geometricGenus_of_completedFibre
    {S C : Scheme} (c : C ⟶ S)
    {R : Type} [CommRing R] [IsDomain R] [HenselianLocalRing R] [IsNoetherianRing R]
    [IsAlgClosed (ResidueField R)] (b : Spec (.of R) ⟶ S)
    [IsProper (pullback.snd c b)] [SmoothOfRelativeDimension 1 (pullback.snd c b)]
    [GeometricallyIntegral (pullback.snd c b)] [GeometricallyConnected (pullback.snd c b)]
    {k : Type} [Field k] (s : Spec (.of k) ⟶ S)
    [IsIntegral (pullback s c : Scheme)] [IsProper (pullback.fst s c)]
    [SmoothOfRelativeDimension 1 (pullback.fst s c)]
    [GeometricallyIntegral (pullback.fst s c)]
    [Algebra k (ResidueField R)]
    (hs : Spec.map (CommRingCat.ofHom (residue R)) ≫ b =
      Spec.algebraMap k (ResidueField R) ≫ s)
    (L : Type) [Field L] [IsAlgClosed L] [Algebra R L] :
    let cR := pullback.snd c b
    let d := pullback.snd cR (Spec.algebraMap R L)
    let _ : Algebra L (pullback cR (Spec.algebraMap R L) : Scheme).functionField :=
      (baseToFunctionField d).toAlgebra
    genusFF L (pullback cR (Spec.algebraMap R L) : Scheme).functionField =
      geometricGenus k (pullback.fst s c) := by
  intro cR d a
  let r := Spec.map (CommRingCat.ofHom (residue R))
  let β := Spec.algebraMap k (ResidueField R)
  let cₛ := pullback.fst s c
  let dₛ := pullback.snd cₛ β
  let hR : IsPullback (pullback.snd cR r) (pullback.fst cR r ≫ pullback.fst c b)
      (β ≫ s) c :=
    hs ▸ (IsPullback.of_hasPullback cR r).flip.paste_vert (IsPullback.of_hasPullback c b).flip
  let hₛ : IsPullback dₛ (pullback.fst cₛ β ≫ pullback.snd s c) (β ≫ s) c :=
    (IsPullback.of_hasPullback cₛ β).flip.paste_vert (IsPullback.of_hasPullback s c)
  let e := hₛ.isoPullback ≪≫ hR.isoPullback.symm
  have he : e.hom ≫ pullback.snd cR r = dₛ := by
    rw [Iso.trans_hom, Iso.symm_hom, Category.assoc, hR.isoPullback_inv_fst,
      hₛ.isoPullback_hom_fst]
  obtain ⟨ε⟩ := nonempty_section_of_completedSmoothProper R cR
  obtain ⟨g, hg⟩ := exists_genusFF_forall_geometricFibre_of_section R cR ε
  have : SmoothOfRelativeDimension 1 d := MorphismProperty.of_isPullback
    (P := @SmoothOfRelativeDimension 1) (IsPullback.of_hasPullback cR (Spec.algebraMap R L))
      inferInstance
  have : SmoothOfRelativeDimension 1 dₛ := MorphismProperty.of_isPullback
    (P := @SmoothOfRelativeDimension 1) (IsPullback.of_hasPullback cₛ β) inferInstance
  exact (hg L (Spec.algebraMap R L) d (Iso.refl _) (Category.id_comp _)).trans
    ((hg (ResidueField R) r dₛ e he).symm.trans
      (geometricGenus_eq_genusFF_baseChange k cₛ (ResidueField R)).symm)

end AnabelianGeometry.WeightFiltration

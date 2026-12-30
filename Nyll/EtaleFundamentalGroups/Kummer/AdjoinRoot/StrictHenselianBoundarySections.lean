/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.Kummer.AdjoinRoot.BoundarySectionCoordinateTransport
public import Nyll.EtaleFundamentalGroups.Kummer.AdjoinRoot.MarkedCurveOpenChart
public import Nyll.EtaleFundamentalGroups.Kummer.AdjoinRoot.StrictHenselianCoverSplitting

/-! # Finite families of boundary sections -/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Polynomial
open scoped TensorProduct

namespace EtaleFundamentalGroups.Kummer

universe u

/-- A finite étale scheme over a strictly Henselian base is covered by
a finite family of disjoint open sections. -/
theorem exists_finite_sections_of_finiteEtale_strictHenselian
    {B : CommRingCat.{u}} [HenselianLocalRing B] [IsSepClosed (IsLocalRing.ResidueField B)]
    {D : Scheme.{u}} (d : D ⟶ Spec B) [IsFiniteEtale d] :
    ∃ (J : Type u) (_ : Finite J) (v : J → (Spec B ⟶ D)),
      (∀ i, IsOpenImmersion (v i) ∧ v i ≫ d = 𝟙 _) ∧
      (∀ i j, i ≠ j → Disjoint (Set.range (v i)) (Set.range (v j))) ∧
      ⋃ i, Set.range (v i) = Set.univ := by
  let : IsAffine D := isAffine_of_isAffineHom d
  let A := Γ(D, ⊤)
  let b : B ⟶ A := Spec.preimage (D.isoSpec.inv ≫ d)
  have hb : Spec.map b = D.isoSpec.inv ≫ d := Spec.map_preimage _
  let : Algebra B A := b.hom.toAlgebra
  let : Module.Finite B A := by
    rw [← RingHom.finite_algebraMap]
    exact (IsFinite.SpecMap_iff b).mp (hb.symm ▸ inferInstanceAs (IsFinite (D.isoSpec.inv ≫ d)))
  have hEt : b.hom.Etale := (HasRingHomProperty.Spec_iff (P := @Etale) (φ := b)).mp
    (hb.symm ▸ inferInstanceAs (Etale (D.isoSpec.inv ≫ d)))
  let : Algebra.Etale B A := hEt.toAlgebra
  obtain ⟨e, _⟩ := exists_finiteEtale_strictHenselian_algEquiv_pi B A
  let k := IsLocalRing.ResidueField B
  let J := PrimeSpectrum (k ⊗[B] A)
  let : IsArtinianRing (k ⊗[B] A) := IsArtinianRing.of_finite k _
  let : Finite J := inferInstanceAs (Finite (PrimeSpectrum (k ⊗[B] A)))
  let R : J → CommRingCat := fun _ => B
  let c := Scheme.Spec.mapIso e.toRingEquiv.toCommRingCatIso.op ≪≫ D.isoSpec.symm
  let E := asIso (sigmaSpec R) ≪≫ c
  let v (i : J) := Spec.map (CommRingCat.ofHom (Pi.evalRingHom (fun _ : J => B) i)) ≫ c.hom
  have hv (i : J) : v i = Sigma.ι (fun _ : J => Spec B) i ≫ E.hom := by
    change _ ≫ c.hom = Sigma.ι _ i ≫ sigmaSpec R ≫ c.hom
    rw [ι_sigmaSpec_assoc]
  have hvt (i : J) (a : Spec B) : v i a = E.hom (sigmaMk (fun _ : J => Spec B) ⟨i, a⟩) := by
    rw [hv, Scheme.Hom.comp_apply, sigmaMk_mk]
  refine ⟨J, inferInstance, v, ?_, ?_, ?_⟩
  · intro i
    refine ⟨?_, ?_⟩
    · rw [hv]
      infer_instance
    · change (Spec.map (CommRingCat.ofHom (Pi.evalRingHom (fun _ : J => B) i)) ≫
          Spec.map (CommRingCat.ofHom e.toRingHom) ≫ D.isoSpec.inv) ≫ d = _
      rw [Category.assoc, Category.assoc, ← hb, ← Spec.map_comp, ← Spec.map_comp,
        Spec.map_eq_id]
      ext a
      exact congrFun (e.commutes a) i
  · intro i j hij
    apply Set.disjoint_left.mpr
    rintro z ⟨a, ha⟩ ⟨b, hb⟩
    have hh := (E.hom.homeomorph.injective
      ((hvt i a).symm.trans ((ha.trans hb.symm).trans (hvt j b))))
    exact hij (congrArg Sigma.fst ((sigmaMk (fun _ : J => Spec B)).injective hh))
  · apply Set.eq_univ_of_forall
    intro z
    obtain ⟨⟨i, a⟩, ha⟩ := (sigmaMk (fun _ : J => Spec B)).surjective (E.inv z)
    apply Set.mem_iUnion.mpr
    refine ⟨i, a, ?_⟩
    rw [hvt, ha]
    exact congrArg (fun f : D ⟶ D => f z) E.inv_hom_id

end EtaleFundamentalGroups.Kummer

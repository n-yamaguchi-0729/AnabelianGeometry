/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.Kummer.AdjoinRoot.AffineRootChartSmooth
public import Nyll.EtaleFundamentalGroups.StrictHenselian.GeometricStalkFlat
public import Mathlib.RingTheory.Ideal.GoingDown

/-! # The chosen affine étale neighborhood covers the whole closed section -/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace EtaleFundamentalGroups.Kummer

universe u

/-- An affine étale neighborhood at the closed point of a local closed
section has a prime above every point of the section. -/
theorem exists_prime_of_affine_etaleNeighborhood_of_section
    {R B Ω : Type u} [CommRing R] [CommRing B] [IsLocalRing B] [Field Ω] [IsSepClosed Ω]
    (s : R →+* B) (hs : Function.Surjective s) (ψ : B →+* Ω) [IsLocalHom ψ]
    (V : (Spec (CommRingCat.of R)).Etale)
    (v : (Scheme.pointSmallEtale (Spec.map (CommRingCat.ofHom (ψ.comp s)))).fiber.obj V)
    [IsAffine V.left] (p : PrimeSpectrum R) (hp : RingHom.ker s ≤ p.asIdeal) :
    let β := (((Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫ V.hom.appTop).hom)
    ∃ P : PrimeSpectrum Γ(V.left, ⊤), PrimeSpectrum.comap β P = p := by
  intro β
  let φ := ψ.comp s
  let A := Γ(V.left, ⊤)
  let : Algebra R A := β.toAlgebra
  let : Algebra.Etale R A := affineEtaleNeighborhood_structureMap_etale V
  let S := Spec.map (CommRingCat.ofHom φ)
  let γ := (StrictHenselian.geometricStalkGerm S V v).hom
  let ε := (StrictHenselian.geometricStalkEvaluation S).hom
  let g : A →+* Ω := ε.comp γ
  have hg : g.comp β = φ := by
    rw [show g.comp β = ε.comp (γ.comp β) from RingHom.comp_assoc β γ ε]
    rw [show γ.comp β = StrictHenselian.geometricStalkStructureMap φ from
      StrictHenselian.geometricStalkGerm_comp_structure φ V v]
    exact StrictHenselian.geometricStalkStructureMap_evaluation φ
  let Q := RingHom.ker g
  let q := Q.comap β
  have hq : q = RingHom.ker φ := (RingHom.comap_ker g β).trans (congrArg RingHom.ker hg)
  let : Q.IsPrime := RingHom.ker_isPrime g
  let : Q.LiesOver q := ⟨rfl⟩
  let pB := p.asIdeal.map s
  have hpB : pB.IsPrime := Ideal.map_isPrime_of_surjective hs hp
  have hmax : RingHom.ker ψ = IsLocalRing.maximalIdeal B := by
    rw [RingHom.ker_eq_comap_bot, ← IsLocalRing.maximalIdeal_eq_bot (R := Ω)]
    exact IsLocalRing.maximalIdeal_comap ψ
  have hle : p.asIdeal ≤ q := by
    rw [hq, ← RingHom.comap_ker ψ s, hmax]
    exact Ideal.map_le_iff_le_comap.mp (IsLocalRing.le_maximalIdeal hpB.ne_top)
  obtain ⟨P, _, hP, hPo⟩ := Ideal.exists_ideal_le_liesOver_of_le Q (p := p.asIdeal) (q := q) hle
  exact ⟨⟨P, hP⟩, PrimeSpectrum.ext_iff.mpr (hPo.over.symm)⟩

end EtaleFundamentalGroups.Kummer

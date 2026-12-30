/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AbelianVarieties.Geometry.Torsion.MultiplicationFiniteFlatSubgroupQuotient
public import Nyll.AbelianVarieties.Geometry.Torsion.ConstantKernelActionPair
public import Nyll.AlgebraicCurves.Geometry.AbelianSchemes.GroupLaw.KernelLaw
public import Nyll.SchemeTheory.GroupSchemes.HopfAlgebra.ConstantQuotientFiniteFlat
public import Nyll.SchemeTheory.FiniteEtale.Geometry
public import Mathlib.AlgebraicGeometry.Noetherian

/-! # The actual finite étale multiplication factor with prescribed constant unit fibre -/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NeronModelInfra GoodReductionJacobian
open scoped TensorProduct

universe u

namespace GoodReductionJacobian.RelativeGroupLaw

variable {R : Type u} [CommRing R] {J : Scheme.{u}} {f : J ⟶ Spec (.of R)}
  (G : RelativeGroupLaw R f) (n : ℕ)

local notation "e" => Subtype.val (G.one (𝟙 (Spec (CommRingCat.of R))))
local notation "m" => G.schemeNsmul n
local notation "K" => G.schemeKer n
local notation "j" => pullback.fst m e

/-- The finite étale factor of the actual multiplication map, with its actual
unit fibre and the prescribed morphism on the original multiplication kernel. -/
structure ConstantMultiplicationFactor {H : Scheme.{u}} (g : H ⟶ Spec (.of R)) (π : K ⟶ H) where
  /-- The quotient of the abelian scheme by the kernel of the prescribed constant quotient. -/
  Q : Scheme.{u}
  /-- The morphism from the quotient to the original abelian scheme. -/
  r : Q ⟶ J
  /-- The quotient map over the original base. -/
  q : SchemeHomOver f (r ≫ f)
  /-- The two factors compose to the original multiplication morphism. -/
  comp_eq : q.val ≫ r = m
  /-- The second factor is finite étale. -/
  isFiniteEtale_r : IsFiniteEtale r
  /-- The second factor is surjective. -/
  surjective_r : Surjective r
  /-- The relative group law on the quotient. -/
  law : RelativeGroupLaw R (r ≫ f)
  /-- The quotient map preserves multiplication. -/
  isHom_q : G.IsHom law q
  /-- The morphism to the original abelian scheme preserves multiplication. -/
  isHom_r : law.IsHom G (⟨r, rfl⟩ : SchemeHomOver (r ≫ f) f)
  /-- The map from the original multiplication kernel to the unit fibre of the second factor. -/
  unitMap : K ⟶ pullback r e
  /-- The map on unit fibres is the pullback of the quotient map. -/
  unitPullback : IsPullback j unitMap q.val (pullback.fst r e)
  /-- The identification of the second factor's unit fibre with the prescribed constant scheme. -/
  unitIso : pullback r e ≅ H
  /-- The identification of unit fibres respects their structure maps to the base. -/
  unitIso_over : unitIso.hom ≫ g = pullback.snd r e
  /-- The induced map from the original kernel is the prescribed constant quotient. -/
  unitMap_comp : unitMap ≫ unitIso.hom = π

/-- Taking the quotient by the identity kernel of the prescribed constant
quotient retains that same constant quotient on the unit fibre. -/
theorem nonempty_constantMultiplicationFactor
    (hc : G.IsCommutative) [IsSeparated f]
    [IsFinite m] [Flat m] [Surjective m] [LocallyOfFinitePresentation m]
    {P : Type u} [Finite P]
    (LP : RelativeGroupLaw R (Spec.algebraMap R (P → R)))
    (π : SchemeHomOver (G.schemeKerStr n) (Spec.algebraMap R (P → R)))
    (hπ : (G.schemeKerLaw hc n).IsHom LP π)
    [IsFinite π.val] [Flat π.val] [Surjective π.val] [LocallyOfFinitePresentation π.val] :
    Nonempty (G.ConstantMultiplicationFactor n (Spec.algebraMap R (P → R)) π.val) := by
  let g := Spec.algebraMap R (P → R)
  let LK := G.schemeKerLaw hc n
  have hconst : IsFiniteEtale g := inferInstanceAs
    (IsFiniteEtale (Spec.map (CommRingCat.ofHom (algebraMap R (P → R)))))
  have : IsFinite g := hconst.toIsFinite
  have : IsSeparated g := inferInstance
  have hj : j ≫ f = G.schemeKerStr n :=
    G.endKerι_comp_base (G.nsmul f n RelativeGroupLaw.idPoint)
  let jOver : SchemeHomOver (G.schemeKerStr n) f := ⟨j, hj⟩
  have hjHom : LK.IsHom G jOver := G.schemeKerPointToBase_mul hc n
  have : IsClosedImmersion e := G.isClosedImmersion_one
  have : IsClosedImmersion j := inferInstance
  obtain ⟨N, jN, hNclosed, hNfinite, hNflat, hNlfp, hKpair, LN₀, hNhom⟩ :=
    ConstantKernel.exists_finiteFlat_constantQuotient_kernel LK LP π hπ
  let i : N ⟶ J := jN ≫ j
  have hi : i ≫ f = jN ≫ G.schemeKerStr n :=
    (Category.assoc jN j f).trans (congrArg (jN ≫ ·) hj)
  have htransport {gN : N ⟶ Spec (.of R)} (L' : RelativeGroupLaw R gN) (h : i ≫ f = gN)
      (hh : L'.IsHom G (⟨i, h⟩ : SchemeHomOver gN f)) :
      ∃ LN : RelativeGroupLaw R (i ≫ f), LN.IsHom G (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f) := by
    subst gN
    exact ⟨L', hh⟩
  obtain ⟨LN, hLN⟩ := htransport LN₀ hi (hNhom.comp hjHom)
  have : IsClosedImmersion jN := hNclosed
  have : IsClosedImmersion i := IsClosedImmersion.comp jN j
  have : IsFinite (i ≫ f) := hi.symm ▸ hNfinite
  have : Flat (i ≫ f) := hi.symm ▸ hNflat
  have : LocallyOfFinitePresentation (i ≫ f) := hi.symm ▸ hNlfp
  have hiN : i ≫ m = (i ≫ f) ≫ e := by
    calc
      i ≫ m = jN ≫ (j ≫ m) := Category.assoc jN j m
      _ = jN ≫ (G.schemeKerStr n ≫ e) := congrArg (jN ≫ ·) pullback.condition
      _ = (jN ≫ G.schemeKerStr n) ≫ e := (Category.assoc jN (G.schemeKerStr n) e).symm
      _ = (i ≫ f) ≫ e := congrArg (· ≫ e) hi.symm
  obtain ⟨Q, r, q, hr, hqFlat, hqLfp, hqQc, hqSurj, hpair, LQ, hqHom, _⟩ :=
    exists_groupQuotient_factor_schemeNsmul G hc n i LN hLN hiN
  have : Flat q.val := hqFlat
  have : LocallyOfFinitePresentation q.val := hqLfp
  have : QuasiCompact q.val := hqQc
  have : Surjective q.val := hqSurj
  have hrHom : LQ.IsHom G (⟨r, rfl⟩ : SchemeHomOver (r ≫ f) f) :=
    factor_schemeNsmul_isHom G hc n q hr LQ hqHom
  obtain ⟨γ, hγ, hγact⟩ := exists_subgroupAction_restriction G LK jOver hjHom jN
  obtain ⟨u, D, hunit, hu, hD⟩ :=
    kernel_of_factored_schemeNsmul_iso G n i q.val r hr hpair γ hγ hγact π.val hKpair
  have : Flat u := MorphismProperty.of_isPullback (P := @Flat) hunit hqFlat
  have : Surjective u := MorphismProperty.of_isPullback (P := @Surjective) hunit hqSurj
  have : Epi u := Flat.epi_of_flat_of_surjective u
  have hbase : D.hom ≫ g = pullback.snd r e := by
    apply (cancel_epi u).mp
    calc
      u ≫ D.hom ≫ g = (u ≫ D.hom) ≫ g := (Category.assoc u D.hom g).symm
      _ = π.val ≫ g := congrArg (· ≫ g) hD
      _ = G.schemeKerStr n := π.property
      _ = u ≫ pullback.snd r e := hu.symm
  have : IsFiniteEtale (pullback.snd r e) := by
    rw [← hbase]
    have hIso : IsFiniteEtale D.hom := IsFiniteEtale.of_stacks (finiteEtale.of_isIso D.hom)
    exact MorphismProperty.comp_mem (@IsFiniteEtale : MorphismProperty Scheme.{u})
      D.hom g hIso hconst
  have hrEtale : IsFiniteEtale r :=
    isFiniteEtale_factor_schemeNsmul_of_kernel G n q.val r hr LQ hrHom
  have : Surjective (q.val ≫ r) := by rw [hr]; infer_instance
  exact ⟨⟨Q, r, q, hr, hrEtale, Surjective.of_comp q.val r, LQ, hqHom, hrHom, u, hunit,
    D, hbase, hD⟩⟩

section Coordinates

variable {B P : Type u} [CommRing B] [Algebra R B]

/-- The map of the actual kernel to the constant scheme in its original
finite flat coordinates. -/
def schemeKerConstantMap (E : K ≅ Spec (.of B))
    (hE : E.hom ≫ Spec.algebraMap R B = G.schemeKerStr n) (χ : (P → R) →ₐ[R] B) :
    SchemeHomOver (G.schemeKerStr n) (Spec.algebraMap R (P → R)) := by
  let b := Spec.map (CommRingCat.ofHom χ.toRingHom)
  have ha : CommRingCat.ofHom (algebraMap R (P → R)) ≫ CommRingCat.ofHom χ.toRingHom =
      CommRingCat.ofHom (algebraMap R B) := CommRingCat.hom_ext χ.comp_algebraMap
  have hb : b ≫ Spec.algebraMap R (P → R) = Spec.algebraMap R B :=
    (Spec.map_comp (CommRingCat.ofHom (algebraMap R (P → R)))
      (CommRingCat.ofHom χ.toRingHom)).symm.trans (congrArg Spec.map ha)
  refine ⟨E.hom ≫ b, ?_⟩
  calc
    (E.hom ≫ b) ≫ Spec.algebraMap R (P → R) =
        E.hom ≫ (b ≫ Spec.algebraMap R (P → R)) := Category.assoc _ _ _
    _ = E.hom ≫ Spec.algebraMap R B := congrArg (E.hom ≫ ·) hb
    _ = G.schemeKerStr n := hE

/-- A factor obtained from the original algebra map retains that algebra map
on each kernel point, including at the geometric generic and special fibres. -/
theorem ConstantMultiplicationFactor.point_comp_unitIso
    (E : K ≅ Spec (.of B)) (hE : E.hom ≫ Spec.algebraMap R B = G.schemeKerStr n)
    (χ : (P → R) →ₐ[R] B)
    (F : G.ConstantMultiplicationFactor n (Spec.algebraMap R (P → R))
      (G.schemeKerConstantMap n E hE χ).val)
    {T : Type u} [CommRing T] [Algebra R T] (z : Spec (.of T) ⟶ K) (φ : B →ₐ[R] T)
    (hz : z ≫ E.hom = Spec.map (CommRingCat.ofHom φ.toRingHom)) :
    (z ≫ F.unitMap) ≫ F.unitIso.hom = Spec.map (CommRingCat.ofHom (φ.comp χ).toRingHom) := by
  calc
    (z ≫ F.unitMap) ≫ F.unitIso.hom = z ≫ (F.unitMap ≫ F.unitIso.hom) := Category.assoc _ _ _
    _ = z ≫ (E.hom ≫ Spec.map (CommRingCat.ofHom χ.toRingHom)) := congrArg (z ≫ ·) F.unitMap_comp
    _ = (z ≫ E.hom) ≫ Spec.map (CommRingCat.ofHom χ.toRingHom) := (Category.assoc _ _ _).symm
    _ = Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ Spec.map (CommRingCat.ofHom χ.toRingHom) :=
      congrArg (· ≫ Spec.map (CommRingCat.ofHom χ.toRingHom)) hz
    _ = _ := (Spec.map_comp (CommRingCat.ofHom χ.toRingHom) (CommRingCat.ofHom φ.toRingHom)).symm

/-- Evaluation at the prescribed index gives the literal geometric point of
the corresponding section of the constant unit fibre. -/
theorem ConstantMultiplicationFactor.point_eval_unitIso
    (E : K ≅ Spec (.of B)) (hE : E.hom ≫ Spec.algebraMap R B = G.schemeKerStr n)
    (χ : (P → R) →ₐ[R] B)
    (F : G.ConstantMultiplicationFactor n (Spec.algebraMap R (P → R))
      (G.schemeKerConstantMap n E hE χ).val)
    {T : Type u} [CommRing T] [Algebra R T] (z : Spec (.of T) ⟶ K) (φ : B →ₐ[R] T)
    (hz : z ≫ E.hom = Spec.map (CommRingCat.ofHom φ.toRingHom)) (p : P)
    (hp : ∀ a : P → R, φ (χ a) = algebraMap R T (a p)) :
    (z ≫ F.unitMap) ≫ F.unitIso.hom = Spec.algebraMap R T ≫
      Spec.map (CommRingCat.ofHom (Pi.evalAlgHom R (fun _ : P => R) p).toRingHom) := by
  let ε := Pi.evalAlgHom R (fun _ : P => R) p
  have hφ : φ.comp χ = (Algebra.ofId R T).comp ε := AlgHom.ext hp
  calc
    _ = Spec.map (CommRingCat.ofHom (φ.comp χ).toRingHom) :=
      ConstantMultiplicationFactor.point_comp_unitIso G n E hE χ F z φ hz
    _ = Spec.map (CommRingCat.ofHom ((Algebra.ofId R T).comp ε).toRingHom) :=
      congrArg (fun ψ : (P → R) →ₐ[R] T => Spec.map (CommRingCat.ofHom ψ.toRingHom)) hφ
    _ = Spec.algebraMap R T ≫ Spec.map (CommRingCat.ofHom ε.toRingHom) :=
      Spec.map_comp (CommRingCat.ofHom ε.toRingHom) (CommRingCat.ofHom (algebraMap R T))

variable [IsDomain R] [IsLocalRing R] [IsNoetherianRing R] [Finite P]
  [Module.Finite R B] [Module.Flat R B]

local notation "k" => IsLocalRing.ResidueField R

/-- Closed evaluation of the lifted Hopf map supplies the three geometric
properties needed to form the multiplication quotient. -/
theorem nonempty_constantMultiplicationFactor_of_coordinates
    (E : K ≅ Spec (.of B)) (hE : E.hom ≫ Spec.algebraMap R B = G.schemeKerStr n)
    (χ : (P → R) →ₐ[R] B)
    (hc : G.IsCommutative) [IsSeparated f]
    [IsFinite m] [Flat m] [Surjective m] [LocallyOfFinitePresentation m]
    (LP : RelativeGroupLaw R (Spec.algebraMap R (P → R)))
    (hπ : (G.schemeKerLaw hc n).IsHom LP (G.schemeKerConstantMap n E hE χ))
    (v : P → ((k ⊗[R] B) →ₐ[k] k))
    (hχ : ∀ (p : P) (a : P → R), v p (1 ⊗ₜ[R] χ a) = algebraMap R k (a p)) :
    Nonempty (G.ConstantMultiplicationFactor n (Spec.algebraMap R (P → R))
      (G.schemeKerConstantMap n E hE χ).val) := by
  let b := Spec.map (CommRingCat.ofHom χ.toRingHom)
  let π := G.schemeKerConstantMap n E hE χ
  obtain ⟨hfin, hflat, hsurj⟩ :=
    HopfAlgebra.spec_constantKernelQuotient_finite_flat_surjective χ v hχ
  have : IsFinite b := hfin
  have : Flat b := hflat
  have : Surjective b := hsurj
  have : IsFinite π.val := inferInstanceAs (IsFinite (E.hom ≫ b))
  have : Flat π.val := inferInstanceAs (Flat (E.hom ≫ b))
  have : Surjective π.val := inferInstanceAs (Surjective (E.hom ≫ b))
  have : IsLocallyNoetherian (Spec (.of (P → R))) := inferInstance
  have : LocallyOfFinitePresentation π.val := inferInstance
  exact G.nonempty_constantMultiplicationFactor n hc LP π hπ

end Coordinates

end GoodReductionJacobian.RelativeGroupLaw

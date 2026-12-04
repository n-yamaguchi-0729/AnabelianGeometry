/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.StrictHenselian.GeometricStalkChangeField
public import Nyll.EtaleFundamentalGroups.StrictHenselian.GeometricStalkHenselianMap
public import Nyll.EtaleFundamentalGroups.StrictHenselian.GeometricStalkSpecializationHomExt

/-! # Automorphisms of the geometric stalk and its henselian map -/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace EtaleFundamentalGroups.StrictHenselian

universe u

variable {R Ω : Type u} [CommRing R] [Field Ω] (φ : R →+* Ω)

local notation "s" => Spec.map (CommRingCat.ofHom φ)
local notation "D" => geometricStalk s
local notation "N" => Scheme.pointEtaleNeighborhoods s

private def residuePointTwist (δ : Ω →+* Ω) (hδ : δ.comp φ = φ)
    (W : (Spec (.of R)).Etale) (t : (N).fiber.obj W) : (N).fiber.obj W :=
  Over.homMk (Spec.map (CommRingCat.ofHom δ) ≫ t.left) (by
    rw [Category.assoc, t.w]
    change Spec.map (CommRingCat.ofHom δ) ≫ s = s
    rw [← Spec.map_comp]
    exact congrArg (fun k : R →+* Ω => Spec.map (CommRingCat.ofHom k)) hδ)

private theorem residuePointTwist_naturality (δ : Ω →+* Ω) (hδ : δ.comp φ = φ)
    {W V : (Spec (.of R)).Etale} (g : W ⟶ V) (t : (N).fiber.obj W) :
    (N).fiber.map g (residuePointTwist φ δ hδ W t) =
      residuePointTwist φ δ hδ V ((N).fiber.map g t) := by
  apply Over.OverMorphism.ext
  exact Category.assoc _ _ _

private def geometricStalkResidueMap (δ : Ω →+* Ω) (hδ : δ.comp φ = φ) : D ⟶ D :=
  (N).presheafFiberDesc (fun W t => geometricStalkGerm s W (residuePointTwist φ δ hδ W t)) (by
    intro W V g t
    have h := (N).toPresheafFiber_w g (residuePointTwist φ δ hδ W t)
      (etaleSections (Spec (.of R)))
    rw [residuePointTwist_naturality] at h
    exact h)

private theorem geometricStalkResidueMap_germ (δ : Ω →+* Ω) (hδ : δ.comp φ = φ)
    (W : (Spec (.of R)).Etale) (t : (N).fiber.obj W) :
    geometricStalkGerm s W t ≫ geometricStalkResidueMap φ δ hδ =
      geometricStalkGerm s W (residuePointTwist φ δ hδ W t) :=
  (N).toPresheafFiber_presheafFiberDesc _ _ W t

private theorem geometricStalkResidueMap_inverse (δ : Ω ≃+* Ω)
    (hδ : δ.toRingHom.comp φ = φ) (hδinv : δ.symm.toRingHom.comp φ = φ) :
    geometricStalkResidueMap φ δ.toRingHom hδ ≫
      geometricStalkResidueMap φ δ.symm.toRingHom hδinv = 𝟙 D := by
  apply (N).presheafFiber_hom_ext
  intro W t
  have ht : residuePointTwist φ δ.symm.toRingHom hδinv W
      (residuePointTwist φ δ.toRingHom hδ W t) = t := by
    apply Over.OverMorphism.ext
    change Spec.map (CommRingCat.ofHom δ.symm.toRingHom) ≫
      (Spec.map (CommRingCat.ofHom δ.toRingHom) ≫ t.left) = t.left
    have h : δ.symm.toRingHom.comp δ.toRingHom = RingHom.id Ω :=
      RingHom.ext fun a => δ.symm_apply_apply a
    have hs : Spec.map (CommRingCat.ofHom δ.symm.toRingHom) ≫
        Spec.map (CommRingCat.ofHom δ.toRingHom) = 𝟙 (Spec (.of Ω)) :=
      (Spec.map_comp (CommRingCat.ofHom δ.toRingHom)
        (CommRingCat.ofHom δ.symm.toRingHom)).symm.trans
        ((congrArg (fun k : Ω →+* Ω => Spec.map (CommRingCat.ofHom k)) h).trans
          (Spec.map_id (CommRingCat.of Ω)))
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (fun k : Spec (.of Ω) ⟶ Spec (.of Ω) => k ≫ t.left) hs).trans
        (Category.id_comp _))
  change geometricStalkGerm s W t ≫ (geometricStalkResidueMap φ δ.toRingHom hδ ≫
      geometricStalkResidueMap φ δ.symm.toRingHom hδinv) = geometricStalkGerm s W t ≫ 𝟙 D
  rw [← Category.assoc, geometricStalkResidueMap_germ, geometricStalkResidueMap_germ,
    ht, Category.comp_id]

private theorem geometricStalkResidueMap_evaluation (δ : Ω →+* Ω) (hδ : δ.comp φ = φ) :
    geometricStalkResidueMap φ δ hδ ≫ geometricStalkEvaluation s =
      geometricStalkEvaluation s ≫ CommRingCat.ofHom δ := by
  apply (N).presheafFiber_hom_ext
  intro W t
  change geometricStalkGerm s W t ≫ geometricStalkResidueMap φ δ hδ ≫
      geometricStalkEvaluation s =
    geometricStalkGerm s W t ≫ geometricStalkEvaluation s ≫ CommRingCat.ofHom δ
  rw [← Category.assoc, geometricStalkResidueMap_germ, geometricStalkGerm_evaluation]
  change (Spec.map (CommRingCat.ofHom δ) ≫ t.left).appTop ≫
      (Scheme.ΓSpecIso (CommRingCat.of Ω)).hom = _
  rw [Scheme.Hom.comp_appTop, Category.assoc, Scheme.ΓSpecIso_naturality,
    ← Category.assoc, ← geometricStalkGerm_evaluation]
  exact Category.assoc _ _ _

private theorem geometricStalkResidueMap_structure (δ : Ω →+* Ω) (hδ : δ.comp φ = φ) :
    (geometricStalkResidueMap φ δ hδ).hom.comp (geometricStalkStructureMap φ) =
      geometricStalkStructureMap φ := by
  let W : (Spec (.of R)).Etale := Scheme.Etale.mk (𝟙 (Spec (.of R)))
  let t : (N).fiber.obj W := Over.homMk s (Category.comp_id _)
  have ht : residuePointTwist φ δ hδ W t = t := by
    apply Over.OverMorphism.ext
    change Spec.map (CommRingCat.ofHom δ) ≫ s = s
    rw [← Spec.map_comp]
    exact congrArg (fun k : R →+* Ω => Spec.map (CommRingCat.ofHom k)) hδ
  let γ : Γ(Spec (.of R), ⊤) ⟶ D := geometricStalkGerm s W t
  have hγ : γ ≫ geometricStalkResidueMap φ δ hδ = γ :=
    (geometricStalkResidueMap_germ φ δ hδ W t).trans (congrArg (geometricStalkGerm s W) ht)
  have hcat : ((Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫ γ) ≫
      geometricStalkResidueMap φ δ hδ = (Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫ γ :=
    (Category.assoc _ _ _).trans (congrArg (fun k =>
      (Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫ k) hγ)
  exact congrArg CommRingCat.Hom.hom hcat

/-- An automorphism of the pointing field fixing its original coefficient map
acts on the actual geometric stalk and on its given residue evaluation. -/
theorem exists_geometricStalkRingEquiv_of_residueAutomorphism
    (δ : Ω ≃+* Ω) (hδ : δ.toRingHom.comp φ = φ) :
    ∃ E : D ≃+* D,
      (∀ r : R, E (geometricStalkStructureMap φ r) = geometricStalkStructureMap φ r) ∧
      ∀ x : D, geometricStalkEvaluation s (E x) = δ (geometricStalkEvaluation s x) := by
  have hδinv : δ.symm.toRingHom.comp φ = φ := by
    apply RingHom.ext
    intro a
    exact (congrArg δ.symm (RingHom.congr_fun hδ a)).symm.trans (δ.symm_apply_apply (φ a))
  let G : D ≅ D :=
    { hom := geometricStalkResidueMap φ δ.toRingHom hδ
      inv := geometricStalkResidueMap φ δ.symm.toRingHom hδinv
      hom_inv_id := geometricStalkResidueMap_inverse φ δ hδ hδinv
      inv_hom_id := geometricStalkResidueMap_inverse φ δ.symm hδinv hδ }
  exact ⟨G.commRingCatIsoToRingEquiv,
    RingHom.congr_fun (geometricStalkResidueMap_structure φ _ _),
    ConcreteCategory.congr_hom (geometricStalkResidueMap_evaluation φ _ _)⟩

end EtaleFundamentalGroups.StrictHenselian

open AlgebraicGeometry CategoryTheory IsLocalRing

namespace EtaleFundamentalGroups.StrictHenselian

universe u

/-- An actual map from the pointed étale colimit to a local ring is determined
by its restriction to the base and its value in a field at the closed point. -/
theorem geometricStalk_ringHom_ext_of_structure_residue
    {R S Ω Ψ : Type u} [CommRing R] [CommRing S] [IsLocalRing S]
    [Field Ω] [IsSepClosed Ω] [Field Ψ] (φ : R →+* Ω) (r : S →+* Ψ)
    [IsLocalHom r]
    (F G : geometricStalk (Spec.map (CommRingCat.ofHom φ)) →+* S)
    (hbase : F.comp (geometricStalkStructureMap φ) = G.comp (geometricStalkStructureMap φ))
    (hpoint : r.comp F = r.comp G) : F = G := by
  let s := Spec.map (CommRingCat.ofHom φ)
  let H := geometricStalk s
  let f : H ⟶ CommRingCat.of S := CommRingCat.ofHom F
  let g : H ⟶ CommRingCat.of S := CommRingCat.ofHom G
  suffices h : f = g by exact congrArg CommRingCat.Hom.hom h
  apply (Scheme.pointEtaleNeighborhoods s).presheafFiber_hom_ext
  intro W w
  let l := geometricStalkNeighborhoodLift φ W w
  let p := Spec.map (CommRingCat.ofHom (geometricStalkStructureMap φ))
  let x := Spec.map (CommRingCat.ofHom r)
  have hx : x (closedPoint Ψ) = closedPoint S := Spec_closedPoint
  have hF : (Spec.map f ≫ l) ≫ W.hom = Spec.map f ≫ p := by
    rw [Category.assoc, geometricStalkNeighborhoodLift_comp]
  have hG : (Spec.map g ≫ l) ≫ W.hom = Spec.map f ≫ p := by
    rw [Category.assoc, geometricStalkNeighborhoodLift_comp]
    exact (Spec.map_comp (CommRingCat.ofHom (geometricStalkStructureMap φ)) g).symm.trans
      ((congrArg (fun a : R →+* S => Spec.map (CommRingCat.ofHom a)) hbase.symm).trans
        (Spec.map_comp (CommRingCat.ofHom (geometricStalkStructureMap φ)) f))
  have hp : x ≫ (Spec.map f ≫ l) = x ≫ (Spec.map g ≫ l) := by
    rw [← Category.assoc, ← Category.assoc]
    apply congrArg (fun a : Spec (.of Ψ) ⟶ Spec H => a ≫ l)
    exact (Spec.map_comp f (CommRingCat.ofHom r)).symm.trans
      ((congrArg (fun a : H →+* Ψ => Spec.map (CommRingCat.ofHom a)) hpoint).trans
        (Spec.map_comp g (CommRingCat.ofHom r)))
  have hEq : Spec.map f ≫ l = Spec.map g ≫ l :=
    @Etale.localSource_hom_ext_of_closedPoint S inferInstance inferInstance
      W.left (Spec (.of R)) W.hom inferInstance inferInstance
      (Spec.map f ≫ l) (Spec.map g ≫ l) (hF.trans hG.symm)
      (Spec (.of Ψ)) x (closedPoint Ψ) hx hp
  have hSections (k : H ⟶ CommRingCat.of S) :
      geometricStalkGerm s W w ≫ k =
        (Spec.map k ≫ l).appTop ≫ (Scheme.ΓSpecIso (CommRingCat.of S)).hom := by
    change geometricStalkGerm s W w ≫ k =
      (Spec.map k ≫ geometricStalkNeighborhoodLift φ W w).appTop ≫
        (Scheme.ΓSpecIso (CommRingCat.of S)).hom
    rw [Scheme.Hom.comp_appTop, Category.assoc, Scheme.ΓSpecIso_naturality,
      ← Category.assoc, geometricStalkNeighborhoodLift_appTop]
  exact (hSections f).trans
    ((congrArg (fun q : Spec (.of S) ⟶ W.left =>
      q.appTop ≫ (Scheme.ΓSpecIso (CommRingCat.of S)).hom) hEq).trans (hSections g).symm)

end EtaleFundamentalGroups.StrictHenselian

open AlgebraicGeometry CategoryTheory IsLocalRing

namespace EtaleFundamentalGroups.StrictHenselian

universe u

variable {R S : Type u} [CommRing R] [CommRing S] [HenselianLocalRing S]
  [IsSepClosed (ResidueField S)] (f : R →+* S)

local notation "φ" => RingHom.comp (residue S) f
local notation "D" => geometricStalk (Spec.map (CommRingCat.ofHom φ))

/-- The actual map into the henselian ring intertwines the lifted action of
a residue automorphism with the original automorphism of the target. -/
theorem exists_geometricStalkEquiv_intertwiningHenselian
    (τ : S ≃+* S) (δ : ResidueField S ≃+* ResidueField S)
    (hbase : τ.toRingHom.comp f = f)
    (hres : (residue S).comp τ.toRingHom = δ.toRingHom.comp (residue S)) :
    ∃ E : D ≃+* D,
      (∀ a : R, E (geometricStalkStructureMap φ a) = geometricStalkStructureMap φ a) ∧
      (∀ d : D, geometricStalkEvaluation (Spec.map (CommRingCat.ofHom φ)) (E d) =
        δ (geometricStalkEvaluation (Spec.map (CommRingCat.ofHom φ)) d)) ∧
      τ.toRingHom.comp (geometricStalkToHenselian f) =
        (geometricStalkToHenselian f).comp E.toRingHom := by
  have hδ : δ.toRingHom.comp φ = φ := by
    calc
      _ = (δ.toRingHom.comp (residue S)).comp f := (RingHom.comp_assoc _ _ _).symm
      _ = ((residue S).comp τ.toRingHom).comp f := congrArg (fun g => g.comp f) hres.symm
      _ = (residue S).comp (τ.toRingHom.comp f) := RingHom.comp_assoc _ _ _
      _ = _ := congrArg ((residue S).comp) hbase
  obtain ⟨E, hEbase, hEres⟩ :=
    exists_geometricStalkRingEquiv_of_residueAutomorphism φ δ hδ
  refine ⟨E, hEbase, hEres, ?_⟩
  let L := geometricStalkToHenselian f
  let s := geometricStalkStructureMap φ
  let r := geometricStalkEvaluation (Spec.map (CommRingCat.ofHom φ))
  have hL : L.comp s = f := geometricStalkToHenselian_comp_structure f
  have hLres : (residue S).comp L = r.hom := geometricStalkToHenselian_residue f
  apply geometricStalk_ringHom_ext_of_structure_residue φ (residue S)
  · apply RingHom.ext
    intro a
    change τ (L (s a)) = L (E (s a))
    have h := RingHom.congr_fun hL a
    exact (congrArg τ h).trans ((RingHom.congr_fun hbase a).trans
      (h.symm.trans (congrArg L (hEbase a).symm)))
  · apply RingHom.ext
    intro d
    change residue S (τ (L d)) = residue S (L (E d))
    have h := RingHom.congr_fun hres (L d)
    exact h.trans ((congrArg δ (RingHom.congr_fun hLres d)).trans
      ((hEres d).symm.trans (RingHom.congr_fun hLres (E d)).symm))

end EtaleFundamentalGroups.StrictHenselian

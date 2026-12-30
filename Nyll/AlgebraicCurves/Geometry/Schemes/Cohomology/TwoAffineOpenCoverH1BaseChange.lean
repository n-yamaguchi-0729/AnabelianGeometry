/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Geometry.Picard.BaseChange.StageHom
public import Nyll.SchemeTheory.Cohomology.Cech.TwoChartCech


/-! # Pulling a two-chart diagram along a scheme square

The maps of the two legs into the overlap determine the action on
both cohomology groups. Scalars on each leg are transported by the
Stacks section map of the composite structure morphism.
-/

@[expose] public noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits NeronModelInfra

namespace TwoChartCech

variable {R S : Type u} [CommRing R] [CommRing S]
  {C : Cover.{u, u} R} {D : Cover.{u, u} S}

/-- Compatible semilinear maps on both charts and their intersection. -/
structure Transport (τ : R →+* S) (M : Sections.{u, u, u} C) (N : Sections.{u, u, u} D) where
  /-- Map on the first chart. -/
  left : M.M0 →ₛₗ[τ] N.M0
  /-- Map on the second chart. -/
  right : M.M1 →ₛₗ[τ] N.M1
  /-- Map on the intersection. -/
  middle : M.M01 →ₛₗ[τ] N.M01
  /-- Compatibility with restriction from the first chart. -/
  left_comm : ∀ x, middle (M.r0 x) = N.r0 (left x)
  /-- Compatibility with restriction from the second chart. -/
  right_comm : ∀ x, middle (M.r1 x) = N.r1 (right x)

namespace Transport

variable {τ : R →+* S} {M : Sections.{u, u, u} C} {N : Sections.{u, u, u} D}
  (F : Transport τ M N)

theorem compatible (x : M.M0 × M.M1) :
    F.middle (M.cechDiff x) = N.cechDiff (F.left x.1, F.right x.2) := by
  simp only [Sections.cechDiff_apply, map_sub, F.right_comm, F.left_comm]

theorem boundaries : LinearMap.range M.cechDiff ≤
    (LinearMap.range N.cechDiff).comap F.middle := by
  rintro _ ⟨x, rfl⟩
  exact ⟨_, (F.compatible x).symm⟩

/-- The induced map on cokernels. -/
def onH1 : M.H1 →ₛₗ[τ] N.H1 :=
  Submodule.mapQ _ _ F.middle F.boundaries

/-- The induced map on kernels. -/
def onH0 : M.H0 →ₛₗ[τ] N.H0 where
  toFun x := ⟨(F.left x.val.1, F.right x.val.2), by
    rw [LinearMap.mem_ker, ← F.compatible, LinearMap.mem_ker.mp x.property, map_zero]⟩
  map_add' x y := Subtype.ext (Prod.ext (map_add F.left _ _) (map_add F.right _ _))
  map_smul' r x := Subtype.ext (Prod.ext (map_smulₛₗ F.left r _) (map_smulₛₗ F.right r _))

end Transport
end TwoChartCech

namespace AlgebraicGeometry.Scheme.TwoAffineOpenCover

variable {R : Type u} [CommRing R] {S : Type u} [CommRing S] {T : Type u} [CommRing T]

/-- A morphism over a base ring map respecting the two charts. -/
structure HomOver (τ : R →+* S) {X : Scheme.{u}} (𝒱 : X.TwoAffineOpenCover)
    (c : X ⟶ Spec (.of R)) {Y : Scheme.{u}} (𝒲 : Y.TwoAffineOpenCover)
    (c' : Y ⟶ Spec (.of S)) where
  /-- Underlying scheme morphism. -/
  hom : Y ⟶ X
  /-- Compatibility with the structure maps. -/
  comm : hom ≫ c = c' ≫ Spec.map (CommRingCat.ofHom τ)
  /-- The first chart maps into the first chart. -/
  U0_le : 𝒲.U0 ≤ hom ⁻¹ᵁ 𝒱.U0
  /-- The second chart maps into the second chart. -/
  U1_le : 𝒲.U1 ≤ hom ⁻¹ᵁ 𝒱.U1

namespace HomOver

variable {τ : R →+* S} {X : Scheme.{u}} {𝒱 : X.TwoAffineOpenCover} {c : X ⟶ Spec (.of R)}
  {Y : Scheme.{u}} {𝒲 : Y.TwoAffineOpenCover} {c' : Y ⟶ Spec (.of S)} (f : HomOver τ 𝒱 c 𝒲 c')

theorem inf_le : 𝒲.U0 ⊓ 𝒲.U1 ≤ f.hom ⁻¹ᵁ (𝒱.U0 ⊓ 𝒱.U1) := by
  exact inf_le_inf f.U0_le f.U1_le

theorem base_square {U : X.Opens} {V : Y.Opens} (h : V ≤ f.hom ⁻¹ᵁ U) :
    c.sectionsRingMap U ≫ f.hom.appLE U V h = CommRingCat.ofHom τ ≫ c'.sectionsRingMap V := by
  rw [Scheme.Hom.sectionsRingMap_comp, f.comm]
  unfold Scheme.Hom.sectionsRingMap
  rw [← Category.assoc (CommRingCat.ofHom τ), Scheme.ΓSpecIso_inv_naturality,
    Category.assoc, Scheme.Hom.comp_appLE]
  rfl

theorem appLE_algebraMap {U : X.Opens} {V : Y.Opens} (h : V ≤ f.hom ⁻¹ᵁ U) (r : R) :
    (f.hom.appLE U V h).hom ((algebraOfHom c U).algebraMap r) =
      (algebraOfHom c' V).algebraMap (τ r) :=
  congrArg (fun t : CommRingCat.of R ⟶ Γ(Y, V) => t.hom r) (f.base_square h)

/-- Semilinear pullback of functions. -/
def sectionsMap {U : X.Opens} {V : Y.Opens} (h : V ≤ f.hom ⁻¹ᵁ U) :
    let := algebraOfHom c U
    let := algebraOfHom c' V
    Γ(X, U) →ₛₗ[τ] Γ(Y, V) := by
  let := algebraOfHom c U
  let := algebraOfHom c' V
  exact
    { (f.hom.appLE U V h).hom.toAddMonoidHom with
      map_smul' := fun r t => (map_mul (f.hom.appLE U V h).hom _ t).trans
        (congrArg (· * (f.hom.appLE U V h).hom t) (f.appLE_algebraMap h r)) }

theorem restrict_square {U U' : X.Opens} {V V' : Y.Opens} (h : V ≤ f.hom ⁻¹ᵁ U)
    (k : V' ≤ f.hom ⁻¹ᵁ U') (i : U' ≤ U) (j : V' ≤ V) (x : Γ(X, U)) :
    (f.hom.appLE U' V' k).hom ((X.presheaf.map (homOfLE i).op).hom x) =
      (Y.presheaf.map (homOfLE j).op).hom ((f.hom.appLE U V h).hom x) := by
  exact congrArg (fun t : Γ(X, U) ⟶ Γ(Y, V') => t.hom x)
    (show X.presheaf.map (homOfLE i).op ≫ f.hom.appLE U' V' k =
      f.hom.appLE U V h ≫ Y.presheaf.map (homOfLE j).op from
      (f.hom.map_appLE k _).trans (f.hom.appLE_map h _).symm)

/-- Pullback on the first chart. -/
def map0 : (𝒱.cover c).A0 →ₛₗ[τ] (𝒲.cover c').A0 := f.sectionsMap f.U0_le
/-- Pullback on the second chart. -/
def map1 : (𝒱.cover c).A1 →ₛₗ[τ] (𝒲.cover c').A1 := f.sectionsMap f.U1_le
/-- Pullback on the overlap. -/
def map01 : (𝒱.cover c).A01 →ₛₗ[τ] (𝒲.cover c').A01 := f.sectionsMap f.inf_le

theorem map0_apply (x : (𝒱.cover c).A0) : f.map0 x = (f.hom.appLE 𝒱.U0 𝒲.U0 f.U0_le).hom x := rfl
theorem map1_apply (x : (𝒱.cover c).A1) : f.map1 x = (f.hom.appLE 𝒱.U1 𝒲.U1 f.U1_le).hom x := rfl
theorem map01_apply (x : (𝒱.cover c).A01) :
    f.map01 x = (f.hom.appLE (𝒱.U0 ⊓ 𝒱.U1) (𝒲.U0 ⊓ 𝒲.U1) f.inf_le).hom x := rfl

theorem map01_ρ0 (x : (𝒱.cover c).A0) :
    f.map01 ((𝒱.cover c).ρ0 x) = (𝒲.cover c').ρ0 (f.map0 x) :=
  f.restrict_square f.U0_le f.inf_le inf_le_left inf_le_left x

theorem map01_ρ1 (x : (𝒱.cover c).A1) :
    f.map01 ((𝒱.cover c).ρ1 x) = (𝒲.cover c').ρ1 (f.map1 x) :=
  f.restrict_square f.U1_le f.inf_le inf_le_right inf_le_right x

/-- Transport of the structure sheaf sections. -/
def onFunctions :
    TwoChartCech.Transport τ (𝒱.structureSheafSections c) (𝒲.structureSheafSections c') where
  left := f.map0
  right := f.map1
  middle := f.map01
  left_comm := f.map01_ρ0
  right_comm x := by
    change f.map01 ((1 : (𝒱.cover c).A01) * (𝒱.cover c).ρ1 x) =
      (1 : (𝒲.cover c').A01) * (𝒲.cover c').ρ1 (f.map1 x)
    simpa only [one_mul] using f.map01_ρ1 x

theorem map01_cechDiff (s : (𝒱.cover c).A0 × (𝒱.cover c).A1) :
    f.map01 ((𝒱.structureSheafSections c).cechDiff s) =
      (𝒲.structureSheafSections c').cechDiff (f.map0 s.1, f.map1 s.2) :=
  f.onFunctions.compatible s

theorem range_cechDiff_le_comap :
    LinearMap.range (𝒱.structureSheafSections c).cechDiff ≤
      (LinearMap.range (𝒲.structureSheafSections c').cechDiff).comap f.map01 :=
  f.onFunctions.boundaries

/-- The induced map on first cohomology. -/
def H1map : (𝒱.structureSheafSections c).H1 →ₛₗ[τ] (𝒲.structureSheafSections c').H1 :=
  f.onFunctions.onH1

theorem H1map_mk (y : (𝒱.cover c).A01) :
    f.H1map (Submodule.Quotient.mk y) = Submodule.Quotient.mk (f.map01 y) := rfl

theorem same_app {p q : Y ⟶ X} (e : p = q) {U : X.Opens} {V : Y.Opens}
    (i : V ≤ p ⁻¹ᵁ U) (j : V ≤ q ⁻¹ᵁ U) : p.appLE U V i = q.appLE U V j := by
  subst q
  rfl

theorem H1map_congr {τ' : R →+* S} {f : HomOver τ 𝒱 c 𝒲 c'} {g : HomOver τ' 𝒱 c 𝒲 c'} (h : f.hom =
  g.hom)
    (x : (𝒱.structureSheafSections c).H1) : f.H1map x = g.H1map x := by
  induction x using Submodule.Quotient.induction_on with
  | H y =>
    rw [H1map_mk, H1map_mk]
    have eq : f.map01 y = g.map01 y := by
      rw [map01_apply, map01_apply, same_app h f.inf_le g.inf_le]
    rw [eq]

/-- Identity morphism of a cover. -/
protected def id (𝒱 : X.TwoAffineOpenCover) (c : X ⟶ Spec (.of R)) :
    HomOver (RingHom.id R) 𝒱 c 𝒱 c :=
  ⟨𝟙 X, (Category.id_comp c).trans ((Category.comp_id c).symm.trans
    (congrArg (c ≫ ·) (Spec.map_id _).symm)), le_rfl, le_rfl⟩

theorem identity_restriction (U : X.Opens) :
    (𝟙 X : X ⟶ X).appLE U U le_rfl = 𝟙 _ :=
  ((𝟙 X : X ⟶ X).app_eq_appLE (U := U)).symm.trans (Scheme.Hom.id_app _)

theorem id_H1map (x : (𝒱.structureSheafSections c).H1) : (HomOver.id 𝒱 c).H1map x = x := by
  induction x using Submodule.Quotient.induction_on with
  | H y =>
    rw [H1map_mk, map01_apply]
    have key : (HomOver.id 𝒱 c).hom.appLE _ _ (HomOver.id 𝒱 c).inf_le = 𝟙 _ :=
      identity_restriction (𝒱.U0 ⊓ 𝒱.U1)
    rw [key]
    rfl

variable {υ : S →+* T} {Z : Scheme.{u}} {𝒳 : Z.TwoAffineOpenCover} {c'' : Z ⟶ Spec (.of T)}

/-- Composition of cover morphisms. -/
def comp (g : HomOver υ 𝒲 c' 𝒳 c'') (f : HomOver τ 𝒱 c 𝒲 c') :
    HomOver (υ.comp τ) 𝒱 c 𝒳 c'' :=
  ⟨g.hom ≫ f.hom, by
    rw [Category.assoc, f.comm, ← Category.assoc, g.comm]
    rw [Category.assoc, ← Spec.map_comp]
    rfl,
    le_trans g.U0_le (g.hom.preimage_mono f.U0_le),
    le_trans g.U1_le (g.hom.preimage_mono f.U1_le)⟩

theorem comp_H1map (g : HomOver υ 𝒲 c' 𝒳 c'') (f : HomOver τ 𝒱 c 𝒲 c')
    (x : (𝒱.structureSheafSections c).H1) :
    (g.comp f).H1map x = g.H1map (f.H1map x) := by
  induction x using Submodule.Quotient.induction_on with
  | H y =>
    rw [H1map_mk, H1map_mk, H1map_mk]
    have eq : f.hom.appLE _ _ f.inf_le ≫ g.hom.appLE _ _ g.inf_le =
        (g.comp f).hom.appLE _ _ (g.comp f).inf_le :=
      g.hom.appLE_comp_appLE f.hom _ _ _ f.inf_le g.inf_le
    have hv : (g.comp f).map01 y = g.map01 (f.map01 y) :=
      congrArg (fun t : Γ(X, 𝒱.U0 ⊓ 𝒱.U1) ⟶ Γ(Z, 𝒳.U0 ⊓ 𝒳.U1) => t.hom y) eq.symm
    rw [hv]

end HomOver

section BaseChange

variable {X : Scheme.{u}} (𝒱 : X.TwoAffineOpenCover) (c : X ⟶ Spec (.of R))
  {A : Type u} [CommRing A] [Algebra R A] {B : Type u} [CommRing B] [Algebra R B]
  {B' : Type u} [CommRing B'] [Algebra R B']

variable (A) in
/-- The projection from a base change. -/
def HomOver.baseChange :
    HomOver (algebraMap R A) 𝒱 c (𝒱.pullback c A) (pullback.snd c (specMap R A)) :=
  ⟨pullback.fst c (specMap R A), pullback.condition, le_rfl, le_rfl⟩

/-- The morphism induced by a change of algebra. -/
def HomOver.stage (g : A →ₐ[R] B) :
    HomOver g.toRingHom (𝒱.pullback c A) (pullback.snd c (specMap R A))
      (𝒱.pullback c B) (pullback.snd c (specMap R B)) :=
  let p := RelPicard.LFP.stageHom R g
  ⟨RelPicard.baseChangeSnd c p, pullback.lift_snd _ _ _,
    (baseChangeSnd_preimage_U0 𝒱 c p).ge, (baseChangeSnd_preimage_U1 𝒱 c p).ge⟩

theorem stage_fst (g : A →ₐ[R] B) :
    (HomOver.stage 𝒱 c g).hom ≫ pullback.fst c (specMap R A) =
      pullback.fst c (specMap R B) :=
  baseChangeSnd_fst c (RelPicard.LFP.stageHom R g)

theorem stage_identity :
    (HomOver.stage 𝒱 c (AlgHom.id R A)).hom = 𝟙 _ := by
  apply pullback.hom_ext
  · rw [stage_fst, Category.id_comp]
  · rw [(HomOver.stage 𝒱 c (AlgHom.id R A)).comm, Category.id_comp]
    rw [show CommRingCat.ofHom (AlgHom.id R A).toRingHom = 𝟙 (CommRingCat.of A) from rfl]
    rw [Spec.map_id, Category.comp_id]

theorem stage_composite (g : A →ₐ[R] B) (k : B →ₐ[R] B') :
    (HomOver.stage 𝒱 c k).hom ≫ (HomOver.stage 𝒱 c g).hom =
      (HomOver.stage 𝒱 c (k.comp g)).hom := by
  apply pullback.hom_ext
  · rw [Category.assoc, stage_fst, stage_fst, stage_fst]
  · exact ((HomOver.stage 𝒱 c k).comp (HomOver.stage 𝒱 c g)).comm.trans
      (HomOver.stage 𝒱 c (k.comp g)).comm.symm

variable (A) in
/-- Pullback on first cohomology along the base change projection. -/
def H1baseChangeMap : (𝒱.structureSheafSections c).H1 →ₛₗ[algebraMap R A]
    ((𝒱.pullback c A).structureSheafSections (pullback.snd c (specMap R A))).H1 :=
  (HomOver.baseChange 𝒱 c A).H1map

/-- Pullback on first cohomology along a change of algebra. -/
def H1stageMap (g : A →ₐ[R] B) :
    ((𝒱.pullback c A).structureSheafSections (pullback.snd c (specMap R A))).H1 →ₛₗ[g.toRingHom]
      ((𝒱.pullback c B).structureSheafSections (pullback.snd c (specMap R B))).H1 :=
  (HomOver.stage 𝒱 c g).H1map

theorem baseChange_map01_apply (y : (𝒱.cover c).A01) :
    (HomOver.baseChange 𝒱 c A).map01 y = ((pullback.fst c (specMap R A)).app (𝒱.U0 ⊓ 𝒱.U1)).hom y
      :=
  congrArg (fun t : Γ(X, 𝒱.U0 ⊓ 𝒱.U1) ⟶ Γ(Limits.pullback c (specMap R A),
    pullback.fst c (specMap R A) ⁻¹ᵁ (𝒱.U0 ⊓ 𝒱.U1)) => t.hom y)
      ((pullback.fst c (specMap R A)).app_eq_appLE (U := 𝒱.U0 ⊓ 𝒱.U1)).symm

theorem H1baseChangeMap_mk (y : (𝒱.cover c).A01) :
    H1baseChangeMap 𝒱 c A (Submodule.Quotient.mk y) =
      Submodule.Quotient.mk ((HomOver.baseChange 𝒱 c A).map01 y) := rfl

theorem H1stageMap_H1baseChangeMap (g : A →ₐ[R] B) (x : (𝒱.structureSheafSections c).H1) :
    H1stageMap 𝒱 c g (H1baseChangeMap 𝒱 c A x) = H1baseChangeMap 𝒱 c B x :=
  ((HomOver.stage 𝒱 c g).comp_H1map (HomOver.baseChange 𝒱 c A) x).symm.trans
    (HomOver.H1map_congr (f := (HomOver.stage 𝒱 c g).comp (HomOver.baseChange 𝒱 c A))
      (g := HomOver.baseChange 𝒱 c B) (stage_fst 𝒱 c g) x)

theorem H1stageMap_id (x : ((𝒱.pullback c A).structureSheafSections (pullback.snd c (specMap R
  A))).H1) :
    H1stageMap 𝒱 c (AlgHom.id R A) x = x :=
  (HomOver.H1map_congr (f := HomOver.stage 𝒱 c (AlgHom.id R A))
    (g := HomOver.id (𝒱.pullback c A) (pullback.snd c (specMap R A)))
    (stage_identity 𝒱 c) x).trans (HomOver.id_H1map x)

theorem H1stageMap_comp (g : A →ₐ[R] B) (g' : B →ₐ[R] B')
    (x : ((𝒱.pullback c A).structureSheafSections (pullback.snd c (specMap R A))).H1) :
    H1stageMap 𝒱 c g' (H1stageMap 𝒱 c g x) = H1stageMap 𝒱 c (g'.comp g) x :=
  ((HomOver.stage 𝒱 c g').comp_H1map (HomOver.stage 𝒱 c g) x).symm.trans
    (HomOver.H1map_congr (f := (HomOver.stage 𝒱 c g').comp (HomOver.stage 𝒱 c g))
      (g := HomOver.stage 𝒱 c (g'.comp g))
      (stage_composite 𝒱 c g g') x)

end BaseChange

end AlgebraicGeometry.Scheme.TwoAffineOpenCover

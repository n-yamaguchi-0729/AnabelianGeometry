/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Geometry.Picard.RelSubPic.BaseChange
public import Nyll.AlgebraicCurves.Geometry.Picard.RelSubPic.Group
public import Nyll.SchemeTheory.Modules.Tensor.PullbackMonoidal
public import Nyll.AlgebraicCurves.Geometry.Deformation.RigKerDualNumber
public import Nyll.AlgebraicCurves.Geometry.Picard.RelSubPic.Presheaf

/-! Transport of rigidified deformation classes along a change of base. -/

@[expose] public section

open CategoryTheory CategoryTheory.Limits NeronModelInfra

universe u

noncomputable section

namespace AlgebraicGeometry.RelPicard

open SmoothProperCurve (baseChange sectionBaseChange specMap)

variable {R : Type u} [CommRing R]

namespace BaseTransport

theorem specMap_comp_specMap (R S T : Type u) [CommRing R] [CommRing S] [CommRing T] [Algebra R S]
    [Algebra S T] [Algebra R T] [IsScalarTower R S T] :
    specMap S T ≫ specMap R S = specMap R T :=
  (Spec.map_comp (CommRingCat.ofHom (algebraMap R S))
    (CommRingCat.ofHom (algebraMap S T))).symm.trans
    (congrArg (fun f : R →+* T => Spec.map (CommRingCat.ofHom f))
      (IsScalarTower.algebraMap_eq R S T).symm)

/-- The identity morphism over equal structure maps. -/
def idOver {T : Scheme.{u}} {t₁ t₂ : T ⟶ Spec (.of R)} (h : t₁ = t₂) : SchemeHomOver t₂ t₁ :=
  ⟨𝟙 _, by rw [Category.id_comp, h]⟩

@[simp] theorem idOver_coe {T : Scheme.{u}} {t₁ t₂ : T ⟶ Spec (.of R)} (h : t₁ = t₂) :
    (idOver h).val = 𝟙 T :=
  rfl

variable {C : Scheme.{u}} (c : C ⟶ Spec (.of R)) (ε : SchemeHomOver (𝟙 _) c)

theorem baseChangeSnd_eq_id {T : Scheme.{u}} {t : T ⟶ Spec (.of R)} (φ : SchemeHomOver t
  t)
    (hφ : φ.val = 𝟙 T) : baseChangeSnd c φ = 𝟙 (pullback c t) :=
  (congrArg (baseChangeSnd c) (Subtype.ext hφ :
    φ = ⟨𝟙 _, Category.id_comp t⟩)).trans (baseChangeSnd_id c t)

namespace RigidifiedLineBundle

variable {c ε}

/-- Pullback along a morphism whose underlying map is the identity. -/
def pullbackAlong_iso_of_coe_eq_id {T : Scheme.{u}} {t : T ⟶ Spec (.of R)}
    (M : RigidifiedLineBundle c ε t) (φ : SchemeHomOver t t) (hφ : φ.val = 𝟙 T) :
    (M.pullbackAlong φ).L ≅ M.L :=
  by
    rw [show φ = ⟨𝟙 _, Category.id_comp t⟩ from Subtype.ext hφ]
    exact M.pullbackAlongIdIso

/-- Pulling back twice along opposite identifications recovers the bundle. -/
def pullbackAlong_idOver_idOver_iso {T : Scheme.{u}} {t₁ t₂ : T ⟶ Spec (.of R)} (h : t₁
  = t₂)
    (M : RigidifiedLineBundle c ε t₁) :
    (((M.pullbackAlong (idOver h)).pullbackAlong (idOver h.symm))).L ≅ M.L :=
  by
    subst t₂
    exact (Scheme.Modules.pullback (baseChangeSnd c (idOver (rfl : t₁ = t₁)))).mapIso
      M.pullbackAlongIdIso ≪≫ M.pullbackAlongIdIso

/-- Pullback preserves the rigidified unit bundle. -/
def unit_pullbackAlong_iso {T T' : Scheme.{u}} {t : T ⟶ Spec (.of R)}
    {t' : T' ⟶ Spec (.of R)} (ψ : SchemeHomOver t' t) :
    ((RigidifiedLineBundle.unit (c := c) (ε := ε) t).pullbackAlong ψ).L ≅
      (RigidifiedLineBundle.unit (c := c) (ε := ε) t').L :=
  Scheme.Modules.pullbackUnitIso (baseChangeSnd c ψ)

/-- Transport an isomorphism of rigidified bundles along pullback. -/
def pullbackAlong_mapIso {T T' : Scheme.{u}} {t : T ⟶ Spec (.of R)}
    {t' : T' ⟶ Spec (.of R)} {M M' : RigidifiedLineBundle c ε t}
    (ψ : SchemeHomOver t' t) (e : M.L ≅ M'.L) : (M.pullbackAlong ψ).L ≅ (M'.pullbackAlong ψ).L :=
  Functor.mapIso (Scheme.Modules.pullback (baseChangeSnd c ψ)) e

/-- The two sides of a square of test schemes pull a bundle back to isomorphic modules. -/
def compareSquare {X Y Z W : Scheme.{u}} {x : X ⟶ Spec (.of R)} {y : Y ⟶ Spec (.of R)}
    {z : Z ⟶ Spec (.of R)} {w : W ⟶ Spec (.of R)} (L : RigidifiedLineBundle c ε x)
    (a : SchemeHomOver y x) (b : SchemeHomOver w y)
    (d : SchemeHomOver z x) (e : SchemeHomOver w z) (comm : b.val ≫ a.val = e.val ≫ d.val) :
    ((L.pullbackAlong a).pullbackAlong b).L ≅ ((L.pullbackAlong d).pullbackAlong e).L :=
  Stacks.Cech.pullbackSquareIso (baseChangeSnd c d) (baseChangeSnd c a)
    (baseChangeSnd c e) (baseChangeSnd c b) (by
      rw [baseChangeSnd_comp, baseChangeSnd_comp]
      exact congrArg _ (Subtype.ext comm)) L.L

end RigidifiedLineBundle

namespace BaseChange

variable (R' : Type u) [CommRing R'] [Algebra R R']

/-- The change of base commutes with pullback of rigidified bundles. -/
def ofR_pullbackAlong_iso {T T'' : Scheme.{u}} {t' : T ⟶ Spec (.of R')}
    {t'' : T'' ⟶ Spec (.of R')} (ψ : SchemeHomOver t'' t')
    (M : RigidifiedLineBundle c ε (t' ≫ specMap R R')) :
    ((BaseChange.ofR c ε R' M).pullbackAlong ψ).L ≅
      (BaseChange.ofR c ε R' (M.pullbackAlong (BaseChange.overR R' ψ))).L :=
  Stacks.Cech.pullbackSquareIso _ _ _ _ (BaseChange.baseChangeSnd_κ_hom c R' ψ) M.L

/-- The change of base preserves the unit bundle. -/
def ofR_unit_iso {T : Scheme.{u}} (t' : T ⟶ Spec (.of R')) :
    (BaseChange.ofR c ε R' (RigidifiedLineBundle.unit (t' ≫ specMap R R'))).L ≅
      (RigidifiedLineBundle.unit (c := baseChange R c R') (ε := sectionBaseChange R' ε) t').L :=
  Scheme.Modules.pullbackUnitIso (BaseChange.κ c R' t').hom

/-- Apply the change of base to an isomorphism. -/
def ofR_mapIso {T : Scheme.{u}} {t' : T ⟶ Spec (.of R')}
    {M M' : RigidifiedLineBundle c ε (t' ≫ specMap R R')} (e : M.L ≅ M'.L) :
    (BaseChange.ofR c ε R' M).L ≅ (BaseChange.ofR c ε R' M').L :=
  Functor.mapIso (Scheme.Modules.pullback (BaseChange.κ c R' t').hom) e

/-- Apply the inverse change of base to an isomorphism. -/
def toR_mapIso {T : Scheme.{u}} {t' : T ⟶ Spec (.of R')}
    {M M' : RigidifiedLineBundle (baseChange R c R') (sectionBaseChange R' ε) t'} (e : M.L ≅ M'.L) :
    (BaseChange.toR c ε R' M).L ≅ (BaseChange.toR c ε R' M').L :=
  Functor.mapIso (Scheme.Modules.pullback (BaseChange.κ c R' t').inv) e

end BaseChange

variable (R' : Type u) [CommRing R'] [Algebra R R'] (B : Type u) [CommRing B]
  [Algebra R' B] [Algebra R B] [IsScalarTower R R' B]

omit [Algebra R R'] [IsScalarTower R R' B] in
theorem fstHom_toRingHom_eq :
    (TrivSqZeroExt.fstHom R B B).toRingHom = (TrivSqZeroExt.fstHom R' B B).toRingHom :=
  rfl

theorem specMap_dualNumber_comp : specMap R' (DualNumber B) ≫ specMap R R' = specMap R (DualNumber
  B) :=
  specMap_comp_specMap R R' (DualNumber B)

end BaseTransport

namespace RigKerDualNumber

open BaseTransport

variable (R' : Type u) [CommRing R'] [Algebra R R'] {C : Scheme.{u}}
  (c : C ⟶ Spec (.of R)) (ε : SchemeHomOver (𝟙 _) c)
  (B : Type u) [CommRing B] [Algebra R' B] [Algebra R B] [IsScalarTower R R' B]

theorem tower_dualNumber :
    Scheme.TwoAffineOpenCover.specMap R (DualNumber B) = specMap R' (DualNumber B) ≫ specMap R R' :=
  (specMap_dualNumber_comp R' B).symm

theorem tower_base : Scheme.TwoAffineOpenCover.specMap R B = specMap R' B ≫ specMap R R' :=
  (specMap_comp_specMap R R' B).symm

variable {c ε} in
/-- Compare pullbacks along equal underlying morphisms. -/
def _root_.AlgebraicGeometry.RelPicard.RigidifiedLineBundle.pullbackAlong_congr_hom
    {T T' : Scheme.{u}} {t : T ⟶ Spec (.of R)} {t' : T' ⟶ Spec (.of R)}
    (M : RigidifiedLineBundle c ε t) (φ ψ : SchemeHomOver t' t) (h : φ.val = ψ.val) :
    (M.pullbackAlong φ).L ≅ (M.pullbackAlong ψ).L :=
  by
    exact eqToIso (congrArg (fun f => (M.pullbackAlong f).L) (Subtype.ext h))

/-- Trivialization of the reduction after changing base. -/
def baseTransportCarrierIso (M : RigKerDualNumber.Carrier c ε B) :
    ((BaseChange.ofR c ε R' (M.val.pullbackAlong (idOver (tower_dualNumber R' B)))).pullbackAlong
        (dualNumberReductionOver R' B)).L ≅
      (RigidifiedLineBundle.unit (c := baseChange R c R') (ε := sectionBaseChange R' ε)
        (Scheme.TwoAffineOpenCover.specMap R' B)).L :=
  by
    let α := idOver (tower_dualNumber (R := R) R' B)
    let β := idOver (tower_base (R := R) R' B)
    let f := dualNumberReductionOver R' B
    let g := dualNumberReductionOver R B
    let e := RigidifiedLineBundle.compareSquare M.val α (BaseChange.overR R' f) g β
      ((Category.comp_id _).trans (Category.id_comp _).symm)
    refine BaseChange.ofR_pullbackAlong_iso c ε R' f (M.val.pullbackAlong α) ≪≫ ?_ ≪≫
      BaseChange.ofR_unit_iso c ε R' (specMap R' B)
    exact BaseChange.ofR_mapIso c ε R' (e ≪≫
      RigidifiedLineBundle.pullbackAlong_mapIso β M.property.some ≪≫
      RigidifiedLineBundle.unit_pullbackAlong_iso β)

/-- Transport a representative of the deformation kernel to the new base. -/
def baseTransportCarrier (M : RigKerDualNumber.Carrier c ε B) :
    RigKerDualNumber.Carrier (baseChange R c R') (sectionBaseChange R' ε) B :=
  ⟨BaseChange.ofR c ε R' (M.val.pullbackAlong (idOver (tower_dualNumber R' B))),
    ⟨baseTransportCarrierIso R' c ε B M⟩⟩

/-- Trivialization of the reduction after returning to the original base. -/
def baseTransportCarrierInvIso
    (M' : RigKerDualNumber.Carrier (baseChange R c R') (sectionBaseChange R' ε) B) :
    (((BaseChange.toR c ε R' M'.val).pullbackAlong (idOver (tower_dualNumber R'
      B).symm)).pullbackAlong
        (dualNumberReductionOver R B)).L ≅
      (RigidifiedLineBundle.unit (c := c) (ε := ε) (Scheme.TwoAffineOpenCover.specMap R B)).L :=
  by
    let α := idOver (tower_dualNumber (R := R) R' B).symm
    let β := idOver (tower_base (R := R) R' B).symm
    let f := dualNumberReductionOver R' B
    let g := dualNumberReductionOver R B
    let e := RigidifiedLineBundle.compareSquare (BaseChange.toR c ε R' M'.val) α g
      (BaseChange.overR R' f) β ((Category.comp_id _).trans (Category.id_comp _).symm)
    refine e ≪≫ ?_ ≪≫ RigidifiedLineBundle.unit_pullbackAlong_iso β
    exact RigidifiedLineBundle.pullbackAlong_mapIso β
      (BaseChange.toR_pullbackAlong_iso c ε R' f M'.val ≪≫
        BaseChange.toR_mapIso c ε R' M'.property.some ≪≫ BaseChange.toR_unit_iso c ε R' _)

/-- Transport a representative back to the original base. -/
def baseTransportCarrierInv
    (M' : RigKerDualNumber.Carrier (baseChange R c R') (sectionBaseChange R' ε) B) :
    RigKerDualNumber.Carrier c ε B :=
  ⟨(BaseChange.toR c ε R' M'.val).pullbackAlong (idOver (tower_dualNumber R' B).symm),
    ⟨baseTransportCarrierInvIso R' c ε B M'⟩⟩

/-- Restrict an equivalence of ambient quotients to predicates stable under both directions. -/
def restrictClasses {A D : Type (u + 1)} [s : Setoid A] [t : Setoid D]
    {P : A → Prop} {Q : D → Prop} (e : Quotient s ≃ Quotient t)
    (f : Subtype P → Subtype Q) (g : Subtype Q → Subtype P)
    (hf : ∀ x : Subtype P, e (Quotient.mk s x.val) = Quotient.mk t (f x).val)
    (hg : ∀ y : Subtype Q, e.symm (Quotient.mk t y.val) = Quotient.mk s (g y).val) :
    Quotient (s.comap (Subtype.val : Subtype P → A)) ≃
      Quotient (t.comap (Subtype.val : Subtype Q → D)) where
  toFun := Quotient.map f fun x y h => @Quotient.exact D t (f x).val (f y).val
    ((hf x).symm.trans ((congrArg e (Quotient.sound h)).trans (hf y)))
  invFun := Quotient.map g fun x y h => @Quotient.exact A s (g x).val (g y).val
    ((hg x).symm.trans ((congrArg e.symm (Quotient.sound h)).trans (hg y)))
  left_inv z := Quotient.inductionOn z fun x =>
    Quotient.sound (@Quotient.exact A s (g (f x)).val x.val (by
      rw [← hg, ← hf, Equiv.symm_apply_apply] : Quotient.mk s (g (f x)).val = Quotient.mk s x.val))
  right_inv z := Quotient.inductionOn z fun y =>
    Quotient.sound (@Quotient.exact D t (f (g y)).val y.val (by
      rw [← hf, ← hg, Equiv.apply_symm_apply] : Quotient.mk t (f (g y)).val = Quotient.mk t y.val))

/-- Identify bundle classes along equal structure morphisms. -/
def relabel {T : Scheme.{u}} {p q : T ⟶ Spec (.of R)} (h : p = q) :
    RigidifiedLineBundle.Classes c ε p ≃ RigidifiedLineBundle.Classes c ε q where
  toFun := RigidifiedLineBundle.classesMap (idOver h)
  invFun := RigidifiedLineBundle.classesMap (idOver h.symm)
  left_inv z := Quotient.inductionOn z fun L => Quotient.sound
    ⟨RigidifiedLineBundle.pullbackAlong_idOver_idOver_iso h L⟩
  right_inv z := Quotient.inductionOn z fun L => Quotient.sound
    ⟨RigidifiedLineBundle.pullbackAlong_idOver_idOver_iso h.symm L⟩

/-- Equivalence of rigidified deformation kernels under change of base. -/
def baseTransport :
    RigKerDualNumber c ε B ≃ RigKerDualNumber (baseChange R c R') (sectionBaseChange R' ε) B :=
  restrictClasses ((relabel c ε (tower_dualNumber R' B)).trans
    (BaseChange.classesEquiv c ε R' (specMap R' (DualNumber B))).symm)
    (baseTransportCarrier R' c ε B) (baseTransportCarrierInv R' c ε B) (fun _ => rfl) (fun _ => rfl)

@[simp] theorem baseTransport_mk (M : RigKerDualNumber.Carrier c ε B) :
    baseTransport R' c ε B (Quotient.mk _ M) = Quotient.mk _ (baseTransportCarrier R' c ε B M) :=
  rfl

@[simp] theorem baseTransport_symm_mk
    (M' : RigKerDualNumber.Carrier (baseChange R c R') (sectionBaseChange R' ε) B) :
    (baseTransport R' c ε B).symm (Quotient.mk _ M') = Quotient.mk _ (baseTransportCarrierInv R' c
      ε B M') :=
  rfl

theorem baseTransport_mul (x y : RigKerDualNumber c ε B) :
    baseTransport R' c ε B (RigKerDualNumber.mul c ε B x y) =
      RigKerDualNumber.mul (baseChange R c R') (sectionBaseChange R' ε) B
        (baseTransport R' c ε B x) (baseTransport R' c ε B y) :=
  by
    refine Quotient.inductionOn₂ x y fun M N => Quotient.sound ?_
    let α := idOver (tower_dualNumber (R := R) R' B)
    let F := Scheme.Modules.pullback (BaseChange.κ c R' (specMap R' (DualNumber B))).hom
    exact (RigidifiedLineBundle.nonempty_tensor_pullbackAlong_iso α M.val N.val).map fun i =>
      F.mapIso i ≪≫ Scheme.Modules.pullbackTensorObjIso _ _ _

theorem baseTransport_one :
    baseTransport R' c ε B (RigKerDualNumber.one c ε B) =
      RigKerDualNumber.one (baseChange R c R') (sectionBaseChange R' ε) B :=
  by
    let α := idOver (tower_dualNumber (R := R) R' B)
    let F := Scheme.Modules.pullback (BaseChange.κ c R' (specMap R' (DualNumber B))).hom
    refine Quotient.sound (?_ : Nonempty (_ ≅ _))
    exact ⟨F.mapIso (Scheme.Modules.pullbackUnitIso (baseChangeSnd c α)) ≪≫
      Scheme.Modules.pullbackUnitIso _⟩

end RigKerDualNumber

end AlgebraicGeometry.RelPicard

end

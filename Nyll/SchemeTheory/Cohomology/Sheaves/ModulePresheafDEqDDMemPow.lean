/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.Cohomology.Cech.ModulePresheafCechFiniteProper
public import Nyll.SchemeTheory.Cohomology.Sheaves.OModulePresheafCoherence
public import Nyll.SchemeTheory.Morphisms.AppLECongr
public import Nyll.SchemeTheory.RingTheory.AdicCompletion.ReesTensorNaturality
public import StacksFrontier.AlgebraicGeometry.Modules.AlternatingCechModuleBaseChange

/-!
# Adic bounds on Čech coboundaries

The affine base change squares of Stacks identify the polynomial charts. The image of the
Rees projection in these coordinates is determined by the degree-one generators of the ideal.
A filtration on cocycles then bounds the loss of precision of primitives.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Polynomial
open AlgebraicGeometry.Scheme.Hom (opens_le_preimage_top)
open Stacks.Cech (baseRingHom)

universe u

namespace AlgebraicCurves.Cohomology.Sheaves.Proofs.ReesCechApproximation.SolKS

variable {A : Type u} [CommRing A] (I : Ideal A) {P : Scheme.{u}} (q : P ⟶ Spec (.of A))

/-- Coefficients for the adic base change. -/
abbrev Rr := ↥(reesAlgebra I)
/-- The spectrum map of the Rees algebra. -/
abbrev sA := Spec.map (CommRingCat.ofHom (algebraMap A (Rr I)))
/-- Base change to the Rees algebra. -/
abbrev P' := pullback q (sA I)
/-- Projection to the original scheme. -/
abbrev fst' := pullback.fst q (sA I)
/-- Structure map of the Rees base change. -/
abbrev π' := pullback.snd q (sA I)

/-- Further base change along the inclusion into the polynomial ring. -/
abbrev sX := Spec.map (CommRingCat.ofHom (reesAlgebra I).val.toRingHom)
/-- The further base change to the polynomial ring. -/
abbrev P₁ := pullback (π' I q) (sX I)
/-- Projection to the Rees base change. -/
abbrev g := pullback.fst (π' I q) (sX I)
/-- Composite projection to the original scheme. -/
abbrev projection := g I q ≫ fst' I q
/-- Projection to the polynomial base. -/
abbrev coordinate := pullback.snd (π' I q) (sX I)

scoped instance : IsAffineHom (fst' I q) :=
  isAffineHom_isStableUnderBaseChange.of_isPullback (IsPullback.of_hasPullback q (sA I)).flip
    (isAffineHom_of_isAffine _)

scoped instance : IsAffineHom (g I q) :=
  isAffineHom_isStableUnderBaseChange.of_isPullback (IsPullback.of_hasPullback (π' I q) (sX I)).flip
    (isAffineHom_of_isAffine _)

/-- The base ring map on an open set. -/
abbrev alg (U : P.Opens) := (baseRingHom q U).hom

/-- The section 1 induces the structural map on the two base changes. -/
def φg : OModulePresheaf.Hom (OModulePresheaf.unit (π' I q))
    (OModulePresheaf.pushforwardUnit (π' I q) (g I q)) :=
  OModulePresheaf.scalarAction _ (fun U => (1 : Γ(P₁ I q, g I q ⁻¹ᵁ U))) fun {_ _} h =>
    map_one ((P₁ I q).presheaf.map (homOfLE ((g I q).preimage_mono h)).op).hom

theorem φg_app (U : (P' I q).Opens) (x : Γ(P' I q, U)) :
    (φg I q).app U x = ((g I q).appLE U (g I q ⁻¹ᵁ U) le_rfl).hom x :=
  mul_one (((g I q).appLE U (g I q ⁻¹ᵁ U) le_rfl).hom x)

/-- Image presheaf of the structural map. -/
abbrev F' := OModulePresheaf.im (φg I q)

/-- The underlying section on the polynomial base change. -/
abbrev F'val {U : (P' I q).Opens} (x : (F' I q).obj U) : Γ(P₁ I q, g I q ⁻¹ᵁ U) :=
  (OModulePresheaf.imCokerSES (φg I q)).inc.app U x

theorem F'_ext {U : (P' I q).Opens} {x y : (F' I q).obj U}
    (h : F'val I q x = F'val I q y) : x = y :=
  (OModulePresheaf.imCokerSES (φg I q)).injective U h

theorem F'_res_val {W U : (P' I q).Opens} (h : W ≤ U) (x : (F' I q).obj U) :
    F'val I q ((F' I q).res h x) =
      (P₁ I q).presheaf.map (homOfLE ((g I q).preimage_mono h)).op (F'val I q x) :=
  (OModulePresheaf.imCokerSES (φg I q)).inc.naturality_apply h x

/-- Sections of the affine line commute with extension of the coefficient ring. -/
theorem polynomialSquare {S : CommRingCat.{u}} (f : CommRingCat.of A ⟶ S) :
    IsPushout f (CommRingCat.ofHom (algebraMap A A[X])) (CommRingCat.ofHom (C : S →+* S[X]))
      (CommRingCat.ofHom (mapRingHom f.hom)) := by
  let b := CommRingCat.ofHom (algebraMap A A[X])
  let c := CommRingCat.ofHom (C : S →+* S[X])
  let d := CommRingCat.ofHom (mapRingHom f.hom)
  have comm : f ≫ c = b ≫ d := by
    refine CommRingCat.hom_ext (RingHom.ext fun a => ?_)
    change C (f a) = Polynomial.map f.hom (C a)
    rw [Polynomial.map_C]
  let lift (t : PushoutCocone f b) : CommRingCat.of S[X] ⟶ t.pt :=
    CommRingCat.ofHom (eval₂RingHom t.inl.hom (t.inr X))
  refine IsPushout.of_isColimit (PushoutCocone.IsColimit.mk comm lift ?_ ?_ ?_)
  · intro t
    exact CommRingCat.hom_ext (RingHom.ext fun x => Polynomial.eval₂_C _ _)
  · intro t
    refine CommRingCat.hom_ext (Polynomial.ringHom_ext (fun a => ?_) ?_)
    · change eval₂ t.inl.hom (t.inr X) (Polynomial.map f.hom (C a)) = t.inr (C a)
      rw [Polynomial.map_C, Polynomial.eval₂_C]
      exact congrArg (fun k : CommRingCat.of A ⟶ t.pt => k a) t.condition
    · change eval₂ t.inl.hom (t.inr X) (Polynomial.map f.hom X) = t.inr X
      rw [Polynomial.map_X, Polynomial.eval₂_X]
  · intro t m hm hn
    refine CommRingCat.hom_ext (Polynomial.ringHom_ext (fun a => ?_) ?_)
    · exact (congrArg (fun k : S ⟶ t.pt => k a) hm).trans (Polynomial.eval₂_C _ _).symm
    · have he : m (Polynomial.map f.hom X) = t.inr X :=
        congrArg (fun k : CommRingCat.of A[X] ⟶ t.pt => k X) hn
      rw [Polynomial.map_X] at he
      exact he.trans (Polynomial.eval₂_X _ _).symm

private theorem pushoutOver {B : Type u} [CommRing B] (f : A →+* B)
    {Y : Scheme.{u}} (r : Y ⟶ Spec (.of B)) (p : Y ⟶ P)
    (h : IsPullback p r q (Spec.map (CommRingCat.ofHom f))) {U : P.Opens} (hU : IsAffineOpen U)
    {W : Y.Opens} (e : W = p ⁻¹ᵁ U) :
    IsPushout (baseRingHom q U) (CommRingCat.ofHom f) (p.appLE U W e.le) (baseRingHom r W) := by
  subst W
  rw [Scheme.Hom.appLE_eq_app]
  exact Stacks.Cech.isPushout_baseRingHom f q r p h hU

/-- The polynomial range of any compatible map from the pushout is the extended Rees algebra. -/
private theorem polynomialRange {S T : CommRingCat.{u}} (f : CommRingCat.of A ⟶ S)
    (a : S ⟶ T) (b : CommRingCat.of (Rr I) ⟶ T)
    (sq : IsPushout f (CommRingCat.ofHom (algebraMap A (Rr I))) a b)
    (u : T →+* S[X]) (ha : ∀ x, u (a x) = C x)
    (hb : ∀ r : Rr I, u (b r) = Polynomial.map f.hom r.val) :
    u.range = (reesAlgebra (I.map f.hom)).toSubring := by
  let image : Subalgebra S S[X] :=
    { u.range with
      algebraMap_mem' := fun x => ⟨a x, ha x⟩ }
  have generated : reesAlgebra (I.map f.hom) ≤ image := by
    rw [← adjoin_monomial_eq_reesAlgebra, Algebra.adjoin_le_iff]
    change Submodule.map (monomial 1 : S →ₗ[S] S[X])
      (Submodule.span S (f.hom '' (I : Set A))) ≤ image.toSubmodule
    rw [Submodule.map_span, Submodule.span_le]
    rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    let r : Rr I := ⟨monomial 1 x, reesAlgebra.monomial_mem.mpr (by rw [pow_one]; exact hx)⟩
    exact ⟨b r, (hb r).trans (Polynomial.map_monomial _)⟩
  refine le_antisymm ?_ (fun _ h => generated h)
  have all : (⊤ : Subring T) ≤ (reesAlgebra (I.map f.hom)).toSubring.comap u := by
    rw [← CommRingCat.closure_range_union_range_eq_top_of_isPushout sq, Subring.closure_le]
    rintro _ (⟨x, rfl⟩ | ⟨r, rfl⟩)
    · change u (a x) ∈ reesAlgebra (I.map f.hom)
      rw [ha]
      exact (reesAlgebra (I.map f.hom)).algebraMap_mem x
    · change u (b r) ∈ reesAlgebra (I.map f.hom)
      rw [hb]
      exact (ReesTensorCoefficients.reesMap f.hom I r).property
  rintro _ ⟨x, rfl⟩
  exact all (Subring.mem_top x)

lemma isCoherent_F' : (F' I q).IsCoherent :=
  OModulePresheaf.isCoherent_im (φg I q) (OModulePresheaf.isCoherent_unit _)

lemma isQuasicoherent_F' : (F' I q).IsQuasicoherent :=
  OModulePresheaf.isQuasicoherent_im (φg I q) (OModulePresheaf.isQuasicoherent_unit _)
    (OModulePresheaf.isQuasicoherent_pushforward (g I q) (OModulePresheaf.unit _)
      (OModulePresheaf.isQuasicoherent_unit _))

variable (K : P.OrderedAffineCover)

variable [IsSeparated q]

/-- Intersection of the lifted cover on the Rees base change. -/
abbrev chart {i : ℕ} (s : K.Idx i) := (K.preimage (fst' I q)).inter s
/-- The corresponding open on the polynomial base change. -/
abbrev overChart {i : ℕ} (s : K.Idx i) := g I q ⁻¹ᵁ chart I q K s
/-- Restriction of functions along the composite projection. -/
abbrev leftMap {i : ℕ} (s : K.Idx i) :=
  (projection I q).appLE (K.inter s) (overChart I q K s)
    (by rw [Scheme.Hom.comp_preimage]; exact (g I q).preimage_mono (K.preimage_inter
      (fst' I q) s).le)

theorem square {i : ℕ} (s : K.Idx i) :
    IsPushout (baseRingHom q (K.inter s)) (CommRingCat.ofHom (algebraMap A A[X]))
      (leftMap I q K s) (baseRingHom (coordinate I q) (overChart I q K s)) := by
  have cart : IsPullback (projection I q) (coordinate I q) q
      (Spec.map (CommRingCat.ofHom (algebraMap A A[X]))) := by
    have eq : Spec.map (CommRingCat.ofHom (algebraMap A A[X])) = sX I ≫ sA I := by
      rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
      rfl
    rw [eq]
    exact (IsPullback.of_hasPullback (π' I q) (sX I)).paste_horiz (IsPullback.of_hasPullback _ _)
  have eq : overChart I q K s = projection I q ⁻¹ᵁ K.inter s := by
    unfold overChart chart projection
    rw [Scheme.Hom.comp_preimage, K.preimage_inter (fst' I q) s]
  exact pushoutOver q (algebraMap A A[X]) (coordinate I q) (projection I q) cart
    (Stacks.Cech.inter_isAffineOpen q K.U K.isAffineOpen s.val) eq

/-- Identify sections on the lifted chart with polynomials. -/
def chartIso {i : ℕ} (s : K.Idx i) :
    Γ(P₁ I q, overChart I q K s) ≅ CommRingCat.of Γ(P, K.inter s)[X] :=
  (square I q K s).isoIsPushout _ _ (polynomialSquare (baseRingHom q (K.inter s)))

/-- Identify sections on a polynomial chart by comparing two pushout squares. -/
def ΦC {i : ℕ} (s : K.Idx i) :
    Γ(P₁ I q, g I q ⁻¹ᵁ (K.preimage (fst' I q)).inter s) ≃+* Γ(P, K.inter s)[X] :=
  (chartIso I q K s).commRingCatIsoToRingEquiv

private theorem onLeft {i : ℕ} (s : K.Idx i) :
    leftMap I q K s ≫ (chartIso I q K s).hom =
      CommRingCat.ofHom (C : Γ(P, K.inter s) →+* Γ(P, K.inter s)[X]) :=
  IsPushout.inl_isoIsPushout_hom _ _ (square I q K s) (polynomialSquare _)

private theorem onRight {i : ℕ} (s : K.Idx i) :
    baseRingHom (coordinate I q) (overChart I q K s) ≫ (chartIso I q K s).hom =
      CommRingCat.ofHom (mapRingHom (alg q (K.inter s))) :=
  IsPushout.inr_isoIsPushout_hom _ _ (square I q K s) (polynomialSquare _)

private theorem commuteSquare {A B C D E F : CommRingCat.{u}}
    (a : A ⟶ C) (b : B ⟶ D) (r : A ⟶ B) (r' : C ⟶ D)
    (f : C ⟶ E) (g : D ⟶ F) (t : E ⟶ F) (i : A ⟶ E) (j : B ⟶ F)
    (h : a ≫ r' = r ≫ b) (ha : a ≫ f = i) (hb : b ≫ g = j) (e : r ≫ j = i ≫ t) :
    a ≫ r' ≫ g = a ≫ f ≫ t := by
  rw [← Category.assoc, h, Category.assoc, hb, ← Category.assoc, ha, e]

theorem ΦC_res {i : ℕ} (s : K.Idx (i + 1)) (j : Fin (i + 2))
    (v : Γ(P₁ I q, g I q ⁻¹ᵁ (K.preimage (fst' I q)).inter (K.face s j))) :
    ΦC I q K s ((P₁ I q).presheaf.map
        (homOfLE ((g I q).preimage_mono
          (CechCochains.inter_le_omit (K.preimage (fst' I q)).U s.val j))).op v) =
      Polynomial.map (P.presheaf.map (homOfLE (CechCochains.inter_le_omit K.U s.val j)).op).hom
        (ΦC I q K (K.face s j) v) := by
  let t := K.face s j
  let r := P.presheaf.map (homOfLE (CechCochains.inter_le_omit K.U s.val j)).op
  let r' := (P₁ I q).presheaf.map
    (homOfLE ((g I q).preimage_mono
          (CechCochains.inter_le_omit (K.preimage (fst' I q)).U s.val j))).op
  have natural : r' ≫ (chartIso I q K s).hom =
      (chartIso I q K t).hom ≫ CommRingCat.ofHom (mapRingHom r.hom) := by
    apply (square I q K t).hom_ext
    · have eq : leftMap I q K t ≫ r' = r ≫ leftMap I q K s := by
        unfold leftMap r r'
        erw [Scheme.Hom.appLE_map, Scheme.Hom.map_appLE]
        rfl
      refine commuteSquare _ _ _ _ _ _ _ _ _ eq (onLeft I q K t) (onLeft I q K s) ?_
      refine CommRingCat.hom_ext (RingHom.ext fun x => ?_)
      change C (r x) = Polynomial.map r.hom (C x)
      exact (Polynomial.map_C r.hom).symm
    · refine commuteSquare _ _ (𝟙 _) _ _ _ _ _ _ ?_ (onRight I q K t) (onRight I q K s) ?_
      · erw [Category.id_comp]
        exact Stacks.Cech.baseRingHom_map (coordinate I q)
          (homOfLE ((g I q).preimage_mono
            (CechCochains.inter_le_omit (K.preimage (fst' I q)).U s.val j))).op
      rw [Category.id_comp]
      refine CommRingCat.hom_ext (RingHom.ext fun p => ?_)
      change Polynomial.map (alg q (K.inter s)) p =
        Polynomial.map r.hom (Polynomial.map (alg q (K.inter t)) p)
      erw [Polynomial.map_map]
      exact congrArg (fun k => Polynomial.map k p)
        (congrArg CommRingCat.Hom.hom (Stacks.Cech.baseRingHom_map q
          (homOfLE (CechCochains.inter_le_omit K.U s.val j)).op)).symm
  exact congrArg (fun k : Γ(P₁ I q, overChart I q K t) ⟶
    CommRingCat.of Γ(P, K.inter s)[X] => k v) natural

theorem polynomial_projection_scalar {i : ℕ} (s : K.Idx i) (a : Γ(P, K.inter s)) :
    ΦC I q K s ((g I q).app (chart I q K s)
      ((fst' I q).appLE (K.inter s) (chart I q K s) (K.preimage_inter (fst' I q) s).le a)) =
        C a := by
  have eq : (fst' I q).appLE (K.inter s) (chart I q K s) (K.preimage_inter (fst' I q) s).le ≫
      (g I q).app (chart I q K s) = leftMap I q K s := by
    rw [Scheme.Hom.app_eq_appLE, Scheme.Hom.appLE_comp_appLE]
  exact congrArg (fun k : Γ(P, K.inter s) ⟶ CommRingCat.of Γ(P, K.inter s)[X] => k a)
    ((congrArg (· ≫ (chartIso I q K s).hom) eq).trans (onLeft I q K s))

private theorem polynomial_projection_base {i : ℕ} (s : K.Idx i) (r : Rr I) :
    ΦC I q K s ((g I q).app (chart I q K s) (baseRingHom (π' I q) (chart I q K s) r)) =
      Polynomial.map (alg q (K.inter s)) r.val := by
  have eq := Stacks.Cech.baseRingHom_comp_app (reesAlgebra I).val.toRingHom
    (π' I q) (coordinate I q) (g I q) (IsPullback.of_hasPullback _ _) (chart I q K s)
  have key := congrArg (· ≫ (chartIso I q K s).hom) eq
  rw [Category.assoc, Category.assoc, onRight] at key
  exact congrArg (fun k : CommRingCat.of (Rr I) ⟶ CommRingCat.of Γ(P, K.inter s)[X] => k r) key

/-- Polynomial coordinates characterize the image on each intersection. -/
theorem polynomial_image_iff {i : ℕ} (s : K.Idx i) (p : Γ(P, K.inter s)[X]) :
    p ∈ reesAlgebra (I.map (alg q (K.inter s))) ↔
      ∃ x : (F' I q).obj (chart I q K s), ΦC I q K s (F'val I q x) = p := by
  let W := chart I q K s
  let a := (fst' I q).appLE (K.inter s) W (K.preimage_inter (fst' I q) s).le
  let b := baseRingHom (π' I q) W
  let u := (ΦC I q K s).toRingHom.comp ((g I q).app W).hom
  have range := polynomialRange I (baseRingHom q (K.inter s)) a b
    (pushoutOver q (algebraMap A (Rr I)) (π' I q) (fst' I q)
      (IsPullback.of_hasPullback q (sA I)) (Stacks.Cech.inter_isAffineOpen q K.U K.isAffineOpen
        s.val) (K.preimage_inter (fst' I q) s))
    u (polynomial_projection_scalar I q K s) (polynomial_projection_base I q K s)
  have formula (y : Γ(P' I q, W)) :
      ΦC I q K s ((φg I q).app W y) = u y := by
    rw [φg_app, Scheme.Hom.appLE_eq_app]
    rfl
  change p ∈ (reesAlgebra (I.map (alg q (K.inter s)))).toSubring ↔ _
  rw [← range, RingHom.mem_range]
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨⟨(φg I q).app W y, y, rfl⟩, formula y⟩
  · rintro ⟨x, hx⟩
    obtain ⟨y, hy⟩ := LinearMap.mem_range.mp x.property
    exact ⟨y, (formula y).symm.trans ((congrArg (ΦC I q K s) hy).trans hx)⟩

private def coefficient {i : ℕ} (s : K.Idx i) (j : ℕ) :
    (F' I q).obj (chart I q K s) →+ Γ(P, K.inter s) :=
  (lcoeff Γ(P, K.inter s) j).toAddMonoidHom.comp
    ((ΦC I q K s).toRingHom.toAddMonoidHom.comp
      ((OModulePresheaf.imCokerSES (φg I q)).inc.app (chart I q K s)).toAddMonoidHom)

private def coeffC (i j : ℕ) :
    (F' I q).cochain (K.preimage (fst' I q)) i →+ (OModulePresheaf.unit q).cochain K i where
  toFun z s := coefficient I q K s j (z s)
  map_zero' := funext fun s => map_zero (coefficient I q K s j)
  map_add' _ _ := funext fun s => map_add (coefficient I q K s j) _ _

private theorem coeffC_mem (i j : ℕ) (z : (F' I q).cochain (K.preimage (fst' I q)) i)
  (s : K.Idx i) :
    (show Γ(P, K.inter s) from coeffC I q K i j z s) ∈ Ideal.map (alg q (K.inter s)) (I ^ j) := by
  rw [Ideal.map_pow]
  let x := z s
  have h := (polynomial_image_iff I q K s (ΦC I q K s (F'val I q x))).mpr ⟨x, rfl⟩
  exact (mem_reesAlgebra_iff _ _).mp h j

private theorem coeffC_d (i j : ℕ) (z : (F' I q).cochain (K.preimage (fst' I q)) i) :
    coeffC I q K (i + 1) j ((F' I q).d (K.preimage (fst' I q)) i z) =
      (OModulePresheaf.unit q).d K i (coeffC I q K i j z) := by
  funext s
  change coefficient I q K s j ((F' I q).d (K.preimage (fst' I q)) i z s) = _
  erw [(F' I q).d_apply (K.preimage (fst' I q)) i z s, map_sum, OModulePresheaf.d_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  erw [map_zsmul]
  refine congrArg (((-1 : ℤ) ^ k.val) • ·) ?_
  let x := z (K.face s k)
  have h := ΦC_res I q K s k (F'val I q x)
  exact (congrArg (fun p : Γ(P, K.inter s)[X] => p.coeff j) h).trans (Polynomial.coeff_map _ _)

private theorem coords_smul {i : ℕ} (s : K.Idx i) (r : Rr I)
    (x : (F' I q).obj (chart I q K s)) :
    ΦC I q K s (F'val I q (r • x)) =
      Polynomial.map (alg q (K.inter s)) r.val * ΦC I q K s (F'val I q x) := by
  let W := chart I q K s
  have h : ((g I q).app W).hom ((baseRingHom (π' I q) W).hom r) =
      (baseRingHom (g I q ≫ π' I q) (g I q ⁻¹ᵁ W)).hom r := by
    rw [Scheme.Hom.app_eq_appLE]
    exact OModulePresheaf.appLE_algebraMap (π := π' I q) (g I q) W r
  change ΦC I q K s ((baseRingHom (g I q ≫ π' I q) (g I q ⁻¹ᵁ W)).hom r * F'val I q x) = _
  rw [← h, map_mul, polynomial_projection_base]

private theorem coeffC_smul (i j : ℕ) (r : Rr I) (z : (F' I q).cochain (K.preimage (fst' I q)) i) :
    coeffC I q K i j (r • z) =
      ∑ t ∈ Finset.HasAntidiagonal.antidiagonal j, r.val.coeff t.1 • coeffC I q K i t.2 z := by
  funext s
  rw [Finset.sum_apply]
  let x := z s
  change (ΦC I q K s (F'val I q (r • x))).coeff j = _
  rw [coords_smul, coeff_mul]
  refine Finset.sum_congr rfl fun t _ => ?_
  exact congrArg (· * (ΦC I q K s (F'val I q x)).coeff t.2) (Polynomial.coeff_map _ _)

private theorem homogeneous (k : ℕ) (b : (OModulePresheaf.unit q).cochain K 1)
    (hb : ∀ s : K.Idx 1, b s ∈ Ideal.map (alg q (K.inter s)) (I ^ k)) :
    ∃ z : (F' I q).cochain (K.preimage (fst' I q)) 1, ∀ j,
      coeffC I q K 1 j z = if j = k then b else 0 := by
  have each (s : K.Idx 1) := (polynomial_image_iff I q K s (monomial k (b s))).mp
    (reesAlgebra.monomial_mem.mpr (by rw [← Ideal.map_pow]; exact hb s))
  choose x hx using each
  refine ⟨x, fun j => ?_⟩
  funext s
  change (ΦC I q K s (F'val I q (x s))).coeff j = _
  rw [hx]
  split
  next h => subst j; exact coeff_monomial_same _ _
  next h => exact coeff_monomial_of_ne _ h

private theorem coeff_ext {i : ℕ} {x y : (F' I q).cochain (K.preimage (fst' I q)) i}
    (h : ∀ j, coeffC I q K i j x = coeffC I q K i j y) : x = y := by
  funext s
  apply F'_ext I q
  apply (ΦC I q K s).injective
  ext j
  exact congrFun (h j) s

end AlgebraicCurves.Cohomology.Sheaves.Proofs.ReesCechApproximation.SolKS

namespace AlgebraicCurves.Cohomology.Sheaves.Proofs.ReesCechApproximation.SolKS

/-- Stabilization lifts from a Noetherian quotient if the chain contains the kernel. -/
private theorem stableQuotient {S X : Type u} [CommRing S] [AddCommGroup X] [Module S X]
    (B : Submodule S X) [_root_.IsNoetherian S (X ⧸ B)]
    (L : ℕ → Submodule S X) (mono : Monotone L) (bound : B ≤ L 0) :
    ∃ c, ∀ k ≥ c, L k ≤ L c :=
by
  let f := B.mkQ
  have ker : LinearMap.ker f ≤ L 0 := by
    unfold f
    rwa [Submodule.ker_mkQ]
  let chain : ℕ →o Submodule S (X ⧸ B) :=
    ⟨fun k => (L k).map f, fun _ _ h => Submodule.map_mono (mono h)⟩
  obtain ⟨c, hc⟩ := (monotone_stabilizes_iff_noetherian (R := S) (M := X ⧸ B)).mpr
    inferInstance chain
  refine ⟨c, fun k hk x hx => ?_⟩
  have mem : f x ∈ chain k := Submodule.mem_map.mpr ⟨x, hx, rfl⟩
  rw [← hc k hk] at mem
  obtain ⟨y, hy, he⟩ := Submodule.mem_map.mp mem
  have diff : x - y ∈ LinearMap.ker f := LinearMap.mem_ker.mpr (by rw [map_sub, he, sub_self])
  exact (sub_add_cancel x y) ▸ (L c).add_mem (mono (Nat.zero_le c) (ker diff)) hy

section Main

variable {A : Type u} [CommRing A] (I : Ideal A) {P : Scheme.{u}}
  (q : P ⟶ Spec (CommRingCat.of A)) [IsProper q] (K : P.OrderedAffineCover)

private abbrev allowed (m : ℕ) : Submodule A ((OModulePresheaf.unit q).cochain K 0) :=
  Submodule.pi Set.univ fun s : K.Idx 0 =>
    let := Scheme.TwoAffineOpenCover.algebraOfHom q (K.inter s)
    (Ideal.map (alg q (K.inter s)) (I ^ m)).restrictScalars A

private abbrev imageAt (m : ℕ) := (allowed I q K m).map ((OModulePresheaf.unit q).d K 0)

omit [IsProper q] in
private theorem weaker {m n : ℕ} (h : m ≤ n) : imageAt I q K n ≤ imageAt I q K m :=
  Submodule.map_mono fun _ hx s hs =>
    Ideal.map_mono (f := alg q (K.inter s)) (Ideal.pow_le_pow_right h) (hx s hs)

/-- In filtration level c, the degree j coefficient has a primitive in I^(j-c). -/
private def filtration (c : ℕ) :
    Submodule (Rr I) (LinearMap.ker ((F' I q).d (K.preimage (fst' I q)) 1)) where
  carrier := {z | ∀ j, coeffC I q K 1 j z.val ∈ imageAt I q K (j - c)}
  zero_mem' j := by
    rw [Submodule.coe_zero, map_zero]
    exact Submodule.zero_mem _
  add_mem' := by
    intro x y hx hy j
    rw [Submodule.coe_add, map_add]
    exact Submodule.add_mem _ (hx j) (hy j)
  smul_mem' := by
    intro r z hz j
    rw [Submodule.coe_smul, coeffC_smul]
    refine Submodule.sum_mem _ fun t ht => ?_
    have deg := Finset.HasAntidiagonal.mem_antidiagonal.mp ht
    obtain ⟨w, hw, eq⟩ := Submodule.mem_map.mp (hz t.2)
    rw [← eq, ← LinearMap.map_smul]
    refine weaker I q K (show j - c ≤ t.1 + (t.2 - c) by omega) ?_
    refine Submodule.mem_map.mpr ⟨r.val.coeff t.1 • w, ?_, rfl⟩
    intro s hs
    change alg q (K.inter s) (r.val.coeff t.1) * (show Γ(P, K.inter s) from w s) ∈
      Ideal.map (alg q (K.inter s)) (I ^ (t.1 + (t.2 - c)))
    rw [pow_add, Ideal.map_mul]
    exact Ideal.mul_mem_mul (Ideal.mem_map_of_mem _ (r.property t.1)) (hw s hs)

private theorem stable [IsNoetherianRing A] :
    ∃ c, ∀ k ≥ c, filtration I q K k ≤ filtration I q K c := by
  let G := F' I q
  let L := K.preimage (fst' I q)
  have : Module.Finite (Rr I) (G.HSucc L 0) :=
    (G.cechFinite_of_isProper (isCoherent_F' I q) (isQuasicoherent_F' I q) L).2 0
  have : _root_.IsNoetherian (Rr I) (G.HSucc L 0) :=
    isNoetherian_of_isNoetherianRing_of_finite _ _
  refine stableQuotient (LinearCech.boundaries (G.d L) 0)
    (filtration I q K) (fun _ _ h _ hz j => weaker I q K (Nat.sub_le_sub_left h j) (hz j)) ?_
  intro z hz j
  obtain ⟨x, hx⟩ := LinearMap.mem_range.mp
    (show z.val ∈ LinearMap.range (G.d L 0) from hz)
  rw [← hx, coeffC_d, Nat.sub_zero]
  exact Submodule.mem_map.mpr ⟨_, fun s _ => coeffC_mem I q K 0 j x s, rfl⟩

theorem _root_.AlgebraicGeometry.OModulePresheaf.exists_d_eq_d_of_forall_d_mem_pow_of_isProper
    {A : Type u} [CommRing A] [IsNoetherianRing A] (I : Ideal A)
    {P : Scheme.{u}} (q : P ⟶ Spec (CommRingCat.of A)) [IsProper q]
    (K : P.OrderedAffineCover) (n : ℕ) :
    ∃ c : ℕ, ∀ w : (OModulePresheaf.unit q).cochain K 0,
      (∀ s : K.Idx 1, (OModulePresheaf.unit q).d K 0 w s ∈
        Ideal.map ((Scheme.ΓSpecIso (CommRingCat.of A)).inv ≫
          q.appLE ⊤ (K.inter s) (opens_le_preimage_top q (K.inter s))).hom
          (I ^ (n + c))) →
      ∃ w' : (OModulePresheaf.unit q).cochain K 0,
        (∀ s : K.Idx 0, w' s ∈
          Ideal.map ((Scheme.ΓSpecIso (CommRingCat.of A)).inv ≫
            q.appLE ⊤ (K.inter s) (opens_le_preimage_top q (K.inter s))).hom
            (I ^ n)) ∧
        (OModulePresheaf.unit q).d K 0 w' = (OModulePresheaf.unit q).d K 0 w := by
  obtain ⟨c, hc⟩ := stable I q K
  refine ⟨c, fun w hw => ?_⟩
  let b := (OModulePresheaf.unit q).d K 0 w
  let k := n + c
  obtain ⟨z, hz⟩ := homogeneous I q K k b hw
  have closed : (F' I q).d (K.preimage (fst' I q)) 1 z = 0 := by
    apply coeff_ext I q K
    intro j
    rw [map_zero, coeffC_d, hz]
    split
    · exact CechCochains.ordD_ordD K.U (OModulePresheaf.unit q).cechAb 0 w
    · exact map_zero _
  let cycle := (⟨z, LinearMap.mem_ker.mpr closed⟩ : LinearMap.ker ((F' I q).d (K.preimage
    (fst' I q)) 1))
  have entry : cycle ∈ filtration I q K k := by
    intro j
    change coeffC I q K 1 j z ∈ imageAt I q K (j - k)
    rw [hz]
    split
    next eq =>
      rw [eq, Nat.sub_self]
      refine Submodule.mem_map.mpr ⟨w, fun s _ => ?_, rfl⟩
      change (show Γ(P, K.inter s) from w s) ∈ Ideal.map (alg q (K.inter s)) (I ^ 0)
      rw [pow_zero, Ideal.one_eq_top, Ideal.map_top]
      exact Submodule.mem_top
    next => exact Submodule.zero_mem _
  have last : coeffC I q K 1 k z ∈ imageAt I q K (k - c) :=
    hc k (Nat.le_add_left c n) entry k
  rw [hz, ite_eq_left rfl, show k - c = n from Nat.add_sub_cancel n c] at last
  obtain ⟨x, hx, hdx⟩ := Submodule.mem_map.mp last
  exact ⟨x, fun s => hx s (Set.mem_univ _), hdx⟩

end Main

end AlgebraicCurves.Cohomology.Sheaves.Proofs.ReesCechApproximation.SolKS

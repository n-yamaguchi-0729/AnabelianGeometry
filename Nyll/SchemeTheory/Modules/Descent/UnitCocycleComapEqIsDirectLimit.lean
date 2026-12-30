/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.Descent.AlgebraDirectLimit
public import Nyll.SchemeTheory.Modules.Descent.GlueOfCocycle
public import Nyll.SchemeTheory.Descent.SectionDirectLimit
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic.Choose

/-! # Finite cocycles on an affine inverse limit

Sections over preimages are contravariant on the slice over the initial
scheme. Using `appLE` on this slice keeps all restrictions on the initial
scheme. The equalities and the covering condition are eventually true in
the directed system, hence true together at one stage.
-/

@[expose] public noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace Filter AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Modules.UnitCocycle

open GlueOfCocycle

namespace Spread

variable {X : Scheme.{u}} {A B C : Over X}

private abbrev Sec (Y : Over X) (U : X.Opens) := Γ(Y.left, Y.hom ⁻¹ᵁ U)

private theorem pre (f : A ⟶ B) (U : X.Opens) :
    A.hom ⁻¹ᵁ U = f.left ⁻¹ᵁ (B.hom ⁻¹ᵁ U) := by
  rw [← Scheme.Hom.comp_preimage, Over.w]

private def pull (f : A ⟶ B) (U : X.Opens) : Sec B U →+* Sec A U :=
  (f.left.appLE _ _ (pre f U).le).hom

private theorem compose (f : A ⟶ B) (g : B ⟶ C) (U : X.Opens) (s : Sec C U) :
    pull f U (pull g U s) = pull (f ≫ g) U s :=
  ConcreteCategory.congr_hom
    (Scheme.Hom.appLE_comp_appLE f.left g.left _ _ _ (pre g U).le (pre f U).le) s

private theorem restrict (f : A ⟶ B) {U V : X.Opens} (h : V ≤ U) (s : Sec B U) :
    pull f V (rO (B.hom.preimage_mono h) s) =
      rO (A.hom.preimage_mono h) (pull f U s) := by
  have eq : B.left.presheaf.map (homOfLE (B.hom.preimage_mono h)).op ≫
      f.left.appLE _ _ (pre f V).le =
      f.left.appLE _ _ (pre f U).le ≫ A.left.presheaf.map (homOfLE (A.hom.preimage_mono h)).op := by
    rw [Scheme.Hom.map_appLE, Scheme.Hom.appLE_map]
  exact ConcreteCategory.congr_hom eq s

private theorem reflect (f : A ⟶ B) (U : X.Opens) {s t : Sec B U}
    (h : pull f U s = pull f U t) :
    f.left.app (B.hom ⁻¹ᵁ U) s = f.left.app (B.hom ⁻¹ᵁ U) t :=
  (rO_bijective_of_le_le (pre f U).le (pre f U).ge).injective h

section Base

variable {D E F : Type u} [CommRing D] [CommRing E] [CommRing F]
  (p : X ⟶ Spec (CommRingCat.of D))

private abbrev fiber (a : D →+* E) : Over X :=
  Over.mk (Limits.pullback.fst p (Spec.map (CommRingCat.ofHom a)))

private def arrow {a : D →+* E} {b : D →+* F} (v : E →+* F) (h : v.comp a = b) :
    fiber p b ⟶ fiber p a :=
  Over.homMk (Limits.pullback.lift (Limits.pullback.fst _ _) (Limits.pullback.snd _ _ ≫ Spec.map
    (CommRingCat.ofHom v))
    (by rw [Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp, h,
      Limits.pullback.condition]))
    (Limits.pullback.lift_fst _ _ _)

private lemma second {a : D →+* E} {b : D →+* F} (v : E →+* F) (h : v.comp a = b) :
    (arrow p v h).left ≫ Limits.pullback.snd p (Spec.map (CommRingCat.ofHom a)) =
      Limits.pullback.snd p (Spec.map (CommRingCat.ofHom b)) ≫ Spec.map (CommRingCat.ofHom v) :=
  Limits.pullback.lift_snd _ _ _

end Base

variable {ι : Type u} [Preorder ι] {G : ι → Type u} [∀ i, CommRing (G i)]
  (φ : ∀ i j : ι, i ≤ j → G i →+* G j) [DirectedSystem G fun i j h => ⇑(φ i j h)]
  {R : Type u} [CommRing R] (g : ∀ i, G i →+* R)
  (hR : StagePresentation (fun i j h => ⇑(φ i j h)) fun i => ⇑(g i))
  (i : ι) (p : X ⟶ Spec (CommRingCat.of (G i))) {j k l : ι}

private def step (a : i ≤ j) (b : j ≤ k) :
    fiber p (φ i k (a.trans b)) ⟶ fiber p (φ i j a) :=
  arrow p (φ j k b) (RingHom.ext fun x => DirectedSystem.map_map' (f := φ) a b x)

private def cone (a : i ≤ j) : fiber p (g i) ⟶ fiber p (φ i j a) :=
  arrow p (g j) (RingHom.ext fun x => hR.commutes i j a x)

private lemma step_snd (a : i ≤ j) (b : j ≤ k) :
    (step φ i p a b).left ≫ Limits.pullback.snd _ _ =
      Limits.pullback.snd _ _ ≫ Spec.map (CommRingCat.ofHom (φ j k b)) :=
  second p (φ j k b) (a := φ i j a) (b := φ i k (a.trans b))
    (RingHom.ext fun x => DirectedSystem.map_map' (f := φ) a b x)

omit [DirectedSystem G fun i j h => ⇑(φ i j h)] in
private lemma cone_snd (a : i ≤ j) :
    (cone φ g hR i p a).left ≫ Limits.pullback.snd _ _ =
      Limits.pullback.snd _ _ ≫ Spec.map (CommRingCat.ofHom (g j)) :=
  second p (g j) (a := φ i j a) (b := g i) (RingHom.ext fun x => hR.commutes i j a x)

private lemma step_comp (a : i ≤ j) (b : j ≤ k) (c : k ≤ l) :
    step φ i p (a.trans b) c ≫ step φ i p a b = step φ i p a (b.trans c) := by
  apply Over.OverMorphism.ext
  apply Limits.pullback.hom_ext
  · exact (Over.w (step φ i p (a.trans b) c ≫ step φ i p a b)).trans
      (Over.w (step φ i p a (b.trans c))).symm
  · change ((step φ i p (a.trans b) c).left ≫ (step φ i p a b).left) ≫ _ = _
    have eq : (φ k l c).comp (φ j k b) = φ j l (b.trans c) :=
      RingHom.ext fun x => DirectedSystem.map_map' (f := φ) b c x
    rw [Category.assoc, step_snd, ← Category.assoc, step_snd, Category.assoc,
      ← Spec.map_comp, ← CommRingCat.ofHom_comp, eq, step_snd]

private lemma cone_comp (a : i ≤ j) (b : j ≤ k) :
    cone φ g hR i p (a.trans b) ≫ step φ i p a b = cone φ g hR i p a := by
  apply Over.OverMorphism.ext
  apply Limits.pullback.hom_ext
  · exact (Over.w (cone φ g hR i p (a.trans b) ≫ step φ i p a b)).trans
      (Over.w (cone φ g hR i p a)).symm
  · change ((cone φ g hR i p (a.trans b)).left ≫ (step φ i p a b).left) ≫ _ = _
    have eq : (g k).comp (φ j k b) = g j := RingHom.ext fun x => hR.commutes j k b x
    rw [Category.assoc, step_snd, ← Category.assoc, cone_snd, Category.assoc,
      ← Spec.map_comp, ← CommRingCat.ofHom_comp, eq, cone_snd]


variable [Nonempty ι] [IsDirected ι (· ≤ ·)] [QuasiCompact p] [QuasiSeparated p]

private theorem represent (U : X.Opens) (hU : IsCompact (U : Set X))
    (s : Sec (fiber p (g i)) U) :
    ∀ᶠ k in atTop, ∀ b : i ≤ k, ∃ t, pull (cone φ g hR i p b) U t = s := by
  obtain ⟨j, a, t, ht⟩ := Scheme.exists_app_eq_of_isCompact_of_isDirectLimit φ g hR i p U hU s
  have eq : pull (cone φ g hR i p a) U t = s :=
    ht _ (Over.w (cone φ g hR i p a)) (cone_snd φ g hR i p a) (pre (cone φ g hR i p a) U)
  refine (eventually_ge_atTop j).mono fun k b _ => ⟨pull (step φ i p a b) U t, ?_⟩
  rw [compose, cone_comp, eq]

private theorem stabilize (a : i ≤ j) (U : X.Opens) (hU : IsCompact (U : Set X))
    (s t : Sec (fiber p (φ i j a)) U)
    (eq : pull (cone φ g hR i p a) U s = pull (cone φ g hR i p a) U t) :
    ∀ᶠ k in atTop, ∀ b : j ≤ k, pull (step φ i p a b) U s = pull (step φ i p a b) U t := by
  obtain ⟨k, b, hk⟩ :=
    Scheme.exists_app_eq_app_of_isCompact_of_isDirectLimit φ g hR i p U hU j a s t
    (by
      intro f h₁ h₂
      have hf : f = (cone φ g hR i p a).left :=
        Limits.pullback.hom_ext (h₁.trans (Over.w (cone φ g hR i p a)).symm) (h₂.trans
          (cone_snd φ g hR i p a).symm)
      subst f
      exact reflect (cone φ g hR i p a) U eq)
  have equal : pull (step φ i p a b) U s = pull (step φ i p a b) U t :=
    congrArg (rO (pre (step φ i p a b) U).le) (hk _ (Over.w (step φ i p a b)) (step_snd φ i p a b))
  refine (eventually_ge_atTop k).mono fun l c _ => ?_
  have e := congrArg (pull (step φ i p (a.trans b) c) U) equal
  rwa [compose, compose, step_comp] at e

end Spread

open Spread in
/-- Descend the actual transition functions on the prescribed finite cover. -/
theorem exists_comap_eq_of_isDirectLimit
    {ι : Type u} [Preorder ι] [Nonempty ι] [IsDirected ι (· ≤ ·)]
    {G : ι → Type u} [∀ i, CommRing (G i)] (φ : ∀ i j : ι, i ≤ j → G i →+* G j)
    [DirectedSystem G fun i j h => ⇑(φ i j h)]
    {R : Type u} [CommRing R] (g : ∀ i, G i →+* R)
    (hR : StagePresentation (fun i j h => ⇑(φ i j h)) fun i => ⇑(g i))
    (i : ι) {X : Scheme.{u}} (fX : X ⟶ Spec (CommRingCat.of (G i))) [QuasiCompact fX]
      [QuasiSeparated fX]
    {κ : Type u} [Finite κ] (W : κ → X.Opens) (hW : ∀ k, IsCompact (W k : Set X))
    (hcov : (⨆ k, (Limits.pullback.fst fX (Spec.map (CommRingCat.ofHom (g i)))) ⁻¹ᵁ W k) = ⊤)
    (gc : Scheme.Modules.UnitCocycle fun k => (Limits.pullback.fst fX (Spec.map (CommRingCat.ofHom
      (g i)))) ⁻¹ᵁ W k) :
    ∃ (j : ι) (hij : i ≤ j) (c : Scheme.Modules.UnitCocycle fun k => (Limits.pullback.fst fX
      (Spec.map (CommRingCat.ofHom (φ i j hij)))) ⁻¹ᵁ W k),
      (⨆ k, (Limits.pullback.fst fX (Spec.map (CommRingCat.ofHom (φ i j hij)))) ⁻¹ᵁ W k) = ⊤ ∧
      ∀ (cX : Limits.pullback fX (Spec.map (CommRingCat.ofHom (g i))) ⟶ Limits.pullback fX
        (Spec.map (CommRingCat.ofHom (φ i j hij)))),
        cX ≫ Limits.pullback.fst fX (Spec.map (CommRingCat.ofHom (φ i j hij))) =
          Limits.pullback.fst fX (Spec.map (CommRingCat.ofHom (g i))) →
        cX ≫ Limits.pullback.snd fX (Spec.map (CommRingCat.ofHom (φ i j hij))) =
          Limits.pullback.snd fX (Spec.map (CommRingCat.ofHom (g i))) ≫ Spec.map (CommRingCat.ofHom
          (g j)) →
        ∀ (a b : κ)
          (e : (Limits.pullback.fst fX (Spec.map (CommRingCat.ofHom (g i)))) ⁻¹ᵁ W a ⊓
            (Limits.pullback.fst fX (Spec.map (CommRingCat.ofHom (g i)))) ⁻¹ᵁ W b =
            cX ⁻¹ᵁ ((Limits.pullback.fst fX (Spec.map (CommRingCat.ofHom (φ i j hij)))) ⁻¹ᵁ W a) ⊓
              cX ⁻¹ᵁ ((Limits.pullback.fst fX (Spec.map (CommRingCat.ofHom (φ i j hij)))) ⁻¹ᵁ W b)),
          (Limits.pullback fX (Spec.map (CommRingCat.ofHom (g i)))).presheaf.map (eqToHom e).op
            ((c.comap cX).u a b) = gc.u a b := by
  have : QuasiSeparatedSpace X := quasiSeparatedSpace_of_quasiSeparated fX
  have compact (a b : κ) : IsCompact ((W a ⊓ W b : X.Opens) : Set X) :=
    (hW a).inter_of_isOpen (hW b) (W a).isOpen (W b).isOpen
  have pairs := Filter.eventually_all.mpr fun (a : κ) =>
    Filter.eventually_all.mpr fun (b : κ) =>
    represent φ g hR i fX (W a ⊓ W b) (compact a b) (gc.u a b)
  obtain ⟨j, hij, lifted⟩ := ((eventually_ge_atTop i).and pairs).exists
  choose u hu using (fun a b => lifted a b hij)
  let q := (fiber fX (φ i j hij)).hom
  have diagonal := Filter.eventually_all.mpr fun (a : κ) =>
    stabilize φ g hR i fX hij (W a ⊓ W a) (compact a a) (u a a) 1
      ((hu a a).trans ((gc.refl a).trans (map_one _).symm))
  have triangles := Filter.eventually_all.mpr fun (a : κ) =>
    Filter.eventually_all.mpr fun (b : κ) =>
    Filter.eventually_all.mpr fun (c : κ) =>
      let T := W a ⊓ W b ⊓ W c
      let ab : T ≤ W a ⊓ W b := inf_le_left
      let bc : T ≤ W b ⊓ W c := le_inf (inf_le_left.trans inf_le_right) inf_le_right
      let ac : T ≤ W a ⊓ W c := le_inf (inf_le_left.trans inf_le_left) inf_le_right
      have hT : IsCompact (T : Set X) :=
        (compact a b).inter_of_isOpen (hW c) (W a ⊓ W b).isOpen (W c).isOpen
      stabilize φ g hR i fX hij T hT
        (rO (q.preimage_mono ab) (u a b) * rO (q.preimage_mono bc) (u b c))
        (rO (q.preimage_mono ac) (u a c))
        (by
          rw [map_mul, Spread.restrict _ ab, Spread.restrict _ bc, Spread.restrict _ ac, hu, hu, hu]
          exact gc.cocycle a b c)
  obtain ⟨l, il, hl⟩ := Scheme.exists_iSup_preimage_eq_top_of_isDirectLimit φ g hR i fX W hcov
  obtain ⟨k, jk, lk, hd, ht⟩ := ((eventually_ge_atTop j).and
    ((eventually_ge_atTop l).and (diagonal.and triangles))).exists
  let v := step φ i fX hij jk
  let w := step φ i fX il lk
  let t := fun a b => pull v (W a ⊓ W b) (u a b)
  refine ⟨k, hij.trans jk, ⟨t, ?_, ?_⟩, ?_, ?_⟩
  · exact fun a => (hd a jk).trans (map_one _)
  · intro a b c
    have e := ht a b c jk
    let ab : W a ⊓ W b ⊓ W c ≤ W a ⊓ W b := inf_le_left
    let bc : W a ⊓ W b ⊓ W c ≤ W b ⊓ W c := le_inf (inf_le_left.trans inf_le_right) inf_le_right
    let ac : W a ⊓ W b ⊓ W c ≤ W a ⊓ W c := le_inf (inf_le_left.trans inf_le_left) inf_le_right
    rw [map_mul, Spread.restrict _ ab, Spread.restrict _ bc, Spread.restrict _ ac] at e
    exact e
  · have eq : (fun a => (fiber fX (φ i k (hij.trans jk))).hom ⁻¹ᵁ W a) =
        (fun a => w.left ⁻¹ᵁ ((fiber fX (φ i l il)).hom ⁻¹ᵁ W a)) :=
      funext fun a => pre w (W a)
    change (⨆ a, (fiber fX (φ i k (hij.trans jk))).hom ⁻¹ᵁ W a) = ⊤
    rw [eq]
    exact w.left.iSup_preimage_eq_top hl
  · intro c h₁ h₂ a b e
    have hc : c = (cone φ g hR i fX (hij.trans jk)).left :=
      Limits.pullback.hom_ext (h₁.trans (Over.w (cone φ g hR i fX (hij.trans jk))).symm)
        (h₂.trans (cone_snd φ g hR i fX (hij.trans jk)).symm)
    subst c
    change pull (cone φ g hR i fX (hij.trans jk)) (W a ⊓ W b)
      (pull (step φ i fX hij jk) (W a ⊓ W b) (u a b)) = _
    rw [compose, cone_comp]
    exact hu a b

end AlgebraicGeometry.Scheme.Modules.UnitCocycle

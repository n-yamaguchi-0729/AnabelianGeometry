/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.GeometricFiber.CoefficientBaseChangeIso
public import Nyll.EtaleFundamentalGroups.GeometricFiber.PointedFiberPathNaturality

/-! # Naturality of relative fibres and specialization paths -/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace AlgebraicGeometry.FiniteEtale

universe u

variable {B S T X : Scheme.{u}} (b : S ⟶ B) (f : X ⟶ B)
  (σ : S ≅ S) (hσ : σ.hom ≫ b = b)

/-- A coefficient automorphism over the original base acts on the literal
pullback of a scheme over that base. -/
def relativeCoefficientIso : Limits.pullback b f ≅ Limits.pullback b f := by
  let m := Limits.pullback.map b f b f σ.hom (𝟙 X) (𝟙 B)
    ((Category.comp_id b).trans hσ.symm) (by rw [Category.comp_id, Category.id_comp])
  have : IsIso m := by
    dsimp only [m]
    infer_instance
  exact asIso m

@[reassoc] theorem relativeCoefficientIso_hom_fst :
    (relativeCoefficientIso b f σ hσ).hom ≫ Limits.pullback.fst b f =
      Limits.pullback.fst b f ≫ σ.hom := by
  change Limits.pullback.lift _ _ _ ≫ Limits.pullback.fst _ _ = _
  exact Limits.pullback.lift_fst _ _ _

@[reassoc] theorem relativeCoefficientIso_hom_snd :
    (relativeCoefficientIso b f σ hσ).hom ≫ Limits.pullback.snd b f =
      Limits.pullback.snd b f := by
  change Limits.pullback.lift _ _ _ ≫ Limits.pullback.snd _ _ = _
  rw [Limits.pullback.lift_snd, Category.comp_id]

/-- The literal geometric fibre maps into the literal relative model. -/
def relativeCoefficientFibreMap (g : T ⟶ S) :
    Limits.pullback (g ≫ b) f ⟶ Limits.pullback b f :=
  Limits.pullback.lift (Limits.pullback.fst (g ≫ b) f ≫ g)
    (Limits.pullback.snd (g ≫ b) f)
    ((Category.assoc _ _ _).trans Limits.pullback.condition)

@[reassoc] theorem relativeCoefficientFibreMap_fst (g : T ⟶ S) :
    relativeCoefficientFibreMap b f g ≫ Limits.pullback.fst b f =
      Limits.pullback.fst (g ≫ b) f ≫ g := Limits.pullback.lift_fst _ _ _

@[reassoc] theorem relativeCoefficientFibreMap_snd (g : T ⟶ S) :
    relativeCoefficientFibreMap b f g ≫ Limits.pullback.snd b f =
      Limits.pullback.snd (g ≫ b) f := Limits.pullback.lift_snd _ _ _

/-- Compatibility on coefficient schemes gives compatibility on the
original relative model and either geometric fibre. -/
theorem relativeCoefficientFibreMap_commutes
    (g : T ⟶ S) (τ : T ≅ T) (hτ : τ.hom ≫ g = g ≫ σ.hom) :
    let hh : τ.hom ≫ (g ≫ b) = g ≫ b :=
      (Category.assoc τ.hom g b).symm.trans ((congrArg (· ≫ b) hτ).trans
        ((Category.assoc g σ.hom b).trans (congrArg (g ≫ ·) hσ)))
    (relativeCoefficientIso (g ≫ b) f τ hh).hom ≫ relativeCoefficientFibreMap b f g =
      relativeCoefficientFibreMap b f g ≫ (relativeCoefficientIso b f σ hσ).hom := by
  intro hh
  apply Limits.pullback.hom_ext
  · simp only [Category.assoc, relativeCoefficientFibreMap_fst,
      relativeCoefficientFibreMap_fst_assoc, relativeCoefficientIso_hom_fst,
      relativeCoefficientIso_hom_fst_assoc, hτ]
  · simp only [Category.assoc, relativeCoefficientFibreMap_snd,
      relativeCoefficientIso_hom_snd]

end AlgebraicGeometry.FiniteEtale

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace AlgebraicGeometry.FiniteEtale

universe u

/-- A morphism on the original relative scheme and its generic source
transports the specialization path and the actual generic monodromy together. -/
theorem relativePath_comp_of_commuting_square
    {W W' S S' : Scheme.{u}} {Ω Λ : Type u} [Field Ω] [Field Λ]
    (a : W ⟶ S) (a' : W' ⟶ S') (f : W ⟶ W') (g : S ⟶ S')
    (h : a ≫ g = f ≫ a')
    (x : Spec (.of Ω) ⟶ W) (y : Spec (.of Λ) ⟶ S)
    (t : fiber (x ≫ a) ≅ fiber y) :
    let hx : (x ≫ a) ≫ g = (x ≫ f) ≫ a' :=
      (Category.assoc x a g).trans ((congrArg (x ≫ ·) h).trans (Category.assoc x f a').symm)
    let t' := pointedFiberPathMap g (x ≫ a) y ((x ≫ f) ≫ a') (y ≫ g) hx rfl t
    ∀ z : π₁ᵉᵗ(x),
      fundamentalGroupHom g y (t.conjAut (fundamentalGroupHom a x z)) =
        t'.conjAut (fundamentalGroupHom a' (x ≫ f) (fundamentalGroupHom f x z)) := by
  intro hx t' z
  have hp := pointedFundamentalGroupHom_conjAut_pointedFiberPathMap g (x ≫ a) y
    ((x ≫ f) ≫ a') (y ≫ g) hx rfl t (fundamentalGroupHom a x z)
  change fundamentalGroupHom g y (t.conjAut (fundamentalGroupHom a x z)) =
    t'.conjAut (pointedFundamentalGroupHom g (x ≫ a) ((x ≫ f) ≫ a') hx
      (fundamentalGroupHom a x z)) at hp
  apply hp.trans
  apply congrArg t'.conjAut
  have h₁ := pointedFundamentalGroupHom_comp a g x (x ≫ a) ((x ≫ f) ≫ a') rfl hx
  have h₂ := pointedFundamentalGroupHom_comp f a' x (x ≫ f) ((x ≫ f) ≫ a') rfl rfl
  have h₃ : pointedFundamentalGroupHom (a ≫ g) x ((x ≫ f) ≫ a')
        ((Category.assoc x a g).symm.trans hx) =
      pointedFundamentalGroupHom (f ≫ a') x ((x ≫ f) ≫ a')
        ((Category.assoc x f a').symm.trans rfl) := by
    simp only [h]
  exact ((DFunLike.congr_fun h₁ z).trans (DFunLike.congr_fun h₃ z)).trans
    (DFunLike.congr_fun h₂ z).symm
/-- The coefficient action on an iterated fibre agrees with the action on
the direct fibre over the original base, under the projection-preserving
comparison. -/
theorem exists_relativeCoefficientIteratedFibreIso
    {B S T X Q : Scheme.{u}} (b : S ⟶ B) (g : T ⟶ S) (f : X ⟶ B)
    (d : Q ⟶ S) (a : Q ⟶ X) (hQ : IsPullback d a b f)
    (σ : S ≅ S) (hσ : σ.hom ≫ b = b) (τ : T ≅ T) (hτ : τ.hom ≫ g = g ≫ σ.hom)
    (F : Q ≅ Q) (hFd : F.hom ≫ d = d ≫ σ.hom) (hFa : F.hom ≫ a = a) :
    let h : τ.hom ≫ (g ≫ b) = g ≫ b :=
      (Category.assoc τ.hom g b).symm.trans ((congrArg (· ≫ b) hτ).trans
        ((Category.assoc g σ.hom b).trans (congrArg (g ≫ ·) hσ)))
    ∃ (I : Limits.pullback g d ≅ Limits.pullback g d)
      (J : Limits.pullback g d ≅ Limits.pullback (g ≫ b) f),
      I.hom ≫ Limits.pullback.fst g d = Limits.pullback.fst g d ≫ τ.hom ∧
      I.hom ≫ Limits.pullback.snd g d = Limits.pullback.snd g d ≫ F.hom ∧
      J.hom ≫ Limits.pullback.fst (g ≫ b) f = Limits.pullback.fst g d ∧
      J.hom ≫ Limits.pullback.snd (g ≫ b) f = Limits.pullback.snd g d ≫ a ∧
      I.hom ≫ J.hom = J.hom ≫ (relativeCoefficientIso (g ≫ b) f τ h).hom := by
  intro h
  let m := Limits.pullback.map g d g d τ.hom F.hom σ.hom hτ.symm hFd.symm
  let _ : IsIso m := by
    dsimp only [m]
    infer_instance
  let I := asIso m
  let whole := (IsPullback.of_hasPullback g d).paste_vert hQ
  let J := whole.isoPullback
  have hI₁ : I.hom ≫ Limits.pullback.fst g d = Limits.pullback.fst g d ≫ τ.hom := by
    change m ≫ Limits.pullback.fst g d = _
    exact Limits.pullback.lift_fst _ _ _
  have hI₂ : I.hom ≫ Limits.pullback.snd g d = Limits.pullback.snd g d ≫ F.hom := by
    change m ≫ Limits.pullback.snd g d = _
    exact Limits.pullback.lift_snd _ _ _
  have hJ₁ : J.hom ≫ Limits.pullback.fst (g ≫ b) f = Limits.pullback.fst g d :=
    whole.isoPullback_hom_fst
  have hJ₂ : J.hom ≫ Limits.pullback.snd (g ≫ b) f = Limits.pullback.snd g d ≫ a :=
    whole.isoPullback_hom_snd
  refine ⟨I, J, hI₁, hI₂, hJ₁, hJ₂, ?_⟩
  apply Limits.pullback.hom_ext
  · rw [Category.assoc I.hom, hJ₁, hI₁, Category.assoc J.hom,
      relativeCoefficientIso_hom_fst, ← Category.assoc, hJ₁]
  · rw [Category.assoc I.hom, hJ₂, ← Category.assoc, hI₂, Category.assoc, hFa,
      Category.assoc J.hom, relativeCoefficientIso_hom_snd, hJ₂]

/-- The geometric fibre formed through the local field is also the scalar
extension of the original geometric fibre. The actual comparison map
commutes with the two compatible coefficient actions. -/
theorem exists_commonCoefficientFibrePullback
    {B S D T X : Scheme.{u}} (b : S ⟶ B) (a : D ⟶ B) (f : X ⟶ B)
    (g : T ⟶ S) (d : T ⟶ D) (h : d ≫ a = g ≫ b) :
    let s := Limits.pullback.fst a f
    let Y := Limits.pullback d s
    let y := Limits.pullback.fst d s
    let j := Limits.pullback.snd d s
    let Z := Limits.pullback b f
    let z := Limits.pullback.fst b f
    let i := Limits.pullback.snd b f
    ∃ P : Y ⟶ Z, IsPullback y P g z ∧ P ≫ i = j ≫ Limits.pullback.snd a f ∧
      ∀ (σ : S ≅ S) (hσ : σ.hom ≫ b = b) (ρ : D ≅ D) (hρ : ρ.hom ≫ a = a)
        (τ : T ≅ T), τ.hom ≫ g = g ≫ σ.hom → τ.hom ≫ d = d ≫ ρ.hom →
      ∃ I : Y ≅ Y,
        I.hom ≫ y = y ≫ τ.hom ∧
        I.hom ≫ j = j ≫ (relativeCoefficientIso a f ρ hρ).hom ∧
        I.hom ≫ P = P ≫ (relativeCoefficientIso b f σ hσ).hom := by
  intro s Y y j Z z i
  let l := Limits.pullback.snd a f
  have hA : IsPullback s l a f := IsPullback.of_hasPullback a f
  have hB : IsPullback z i b f := IsPullback.of_hasPullback b f
  have hY : IsPullback y j d s := IsPullback.of_hasPullback d s
  have hWhole : IsPullback y (j ≫ l) (g ≫ b) f :=
    h ▸ hY.paste_vert hA
  let P : Y ⟶ Z := Limits.pullback.lift (y ≫ g) (j ≫ l)
    ((Category.assoc y g b).trans hWhole.w)
  have hP₁ : P ≫ z = y ≫ g := Limits.pullback.lift_fst _ _ _
  have hP₂ : P ≫ i = j ≫ l := Limits.pullback.lift_snd _ _ _
  have hP : IsPullback y P g z := by
    apply (IsPullback.paste_vert_iff hB hP₁.symm).mp
    rw [hP₂]
    exact hWhole
  refine ⟨P, hP, hP₂, ?_⟩
  intro σ hσ ρ hρ τ hτg hτd
  let F := relativeCoefficientIso a f ρ hρ
  have hF₁ : F.hom ≫ s = s ≫ ρ.hom := relativeCoefficientIso_hom_fst a f ρ hρ
  have hF₂ : F.hom ≫ l = l := relativeCoefficientIso_hom_snd a f ρ hρ
  obtain ⟨I, _, hI₁, hI₂, _, _, _⟩ :=
    exists_relativeCoefficientIteratedFibreIso a d f s l hA ρ hρ τ hτd F hF₁ hF₂
  refine ⟨I, hI₁, hI₂, ?_⟩
  apply Limits.pullback.hom_ext
  · change (I.hom ≫ P) ≫ z = (P ≫ (relativeCoefficientIso b f σ hσ).hom) ≫ z
    rw [Category.assoc I.hom, hP₁, ← Category.assoc, hI₁, Category.assoc, hτg,
      Category.assoc P, relativeCoefficientIso_hom_fst, ← Category.assoc y g σ.hom,
      ← Category.assoc P z σ.hom, hP₁]
  · change (I.hom ≫ P) ≫ i = (P ≫ (relativeCoefficientIso b f σ hσ).hom) ≫ i
    rw [Category.assoc I.hom, hP₂, ← Category.assoc, hI₂,
      Category.assoc, hF₂, Category.assoc P, relativeCoefficientIso_hom_snd, hP₂]

/-- On the completed and original geometric fibres, a pair of compatible
inertia automorphisms gives a commuting square with the actual projection. -/
theorem completedGeometricFibre_inertia_natural
    (k E K L : Type u) [Field k] [Field E] [Field K] [Field L]
    [Algebra k E] [Algebra k K] [Algebra E L] [Algebra K L]
    {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) :
    let a := Spec.algebraMap k E
    let b := Spec.algebraMap k K
    let d := Spec.algebraMap E L
    let g := Spec.algebraMap K L
    let fE := Limits.pullback.fst a f
    ∀ (P : Limits.pullback d fE ⟶ Limits.pullback b f),
      P ≫ Limits.pullback.fst b f = Limits.pullback.fst d fE ≫ g →
      P ≫ Limits.pullback.snd b f = Limits.pullback.snd d fE ≫ Limits.pullback.snd a f →
      ∀ (σ : Gal(K/k)) (τ : Gal(L/E)),
        (∀ z : K, τ (algebraMap K L z) = algebraMap K L (σ z)) →
        (coefficientBaseChangeIso E L fE τ).hom ≫ P =
          P ≫ (coefficientBaseChangeIso k K f σ).hom := by
  intro a b d g fE P h₁ h₂ σ τ hG
  have hring : τ.toRingHom.comp (algebraMap K L) = (algebraMap K L).comp σ.toRingHom :=
    RingHom.ext hG
  let T := Spec.map (CommRingCat.ofHom τ.toRingHom)
  let S := Spec.map (CommRingCat.ofHom σ.toRingHom)
  have hs : T ≫ g = g ≫ S := by
    change Spec.map (CommRingCat.ofHom τ.toRingHom) ≫
      Spec.map (CommRingCat.ofHom (algebraMap K L)) =
      Spec.map (CommRingCat.ofHom (algebraMap K L)) ≫ Spec.map (CommRingCat.ofHom σ.toRingHom)
    rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp, hring]
  let F := (coefficientBaseChangeIso E L fE τ).hom
  let G := (coefficientBaseChangeIso k K f σ).hom
  have hF : F ≫ Limits.pullback.fst d fE = Limits.pullback.fst d fE ≫ T :=
    coefficientBaseChangeIso_hom_fst E L fE τ
  have hG' : G ≫ Limits.pullback.fst b f = Limits.pullback.fst b f ≫ S :=
    coefficientBaseChangeIso_hom_fst k K f σ
  change F ≫ P = P ≫ G
  apply Limits.pullback.hom_ext
  · rw [Category.assoc F, h₁, ← Category.assoc F, hF, Category.assoc, hs,
      Category.assoc P, hG', ← Category.assoc P, h₁]
    exact (Category.assoc _ _ _).symm
  · have hu := coefficientBaseChangeIso_hom_snd E L fE τ
    have hv := coefficientBaseChangeIso_hom_snd k K f σ
    change F ≫ Limits.pullback.snd d fE = _ at hu
    change G ≫ Limits.pullback.snd b f = _ at hv
    rw [Category.assoc F, h₂, ← Category.assoc F, hu, Category.assoc P, hv, h₂]

end AlgebraicGeometry.FiniteEtale

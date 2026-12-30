/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.Morphisms.NoetherianFiniteType
public import Nyll.SchemeTheory.Cohomology.Sheaves.OModulePresheafCoherence
public import Nyll.SchemeTheory.Cohomology.Sheaves.ModulePresheafBasicOpenSectionsFree
public import Nyll.SchemeTheory.Cohomology.Sheaves.ModulePresheafAffSESConnectingHom
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.Data.Fintype.EquivFin
import StacksFrontier.AlgebraicGeometry.Schemes.ZariskiAndSeparation.Separated

/-! # Finiteness from a common coherent image on a dense open -/

@[expose] public section

universe u

open CategoryTheory TopologicalSpace

namespace AlgebraicGeometry.OModulePresheaf

noncomputable section

variable {R : Type u} [CommRing R] {V : Scheme.{u}} {π : V ⟶ Spec (.of R)}

/-- A property stable under all three exact-sequence implications. -/
abbrev ClosedUnderSES (Q : OModulePresheaf π → Prop) : Prop :=
  ∀ A B C : OModulePresheaf π, Nonempty (AffSES A B C) →
    A.IsCoherent → A.IsQuasicoherent → B.IsCoherent → B.IsQuasicoherent →
    C.IsCoherent → C.IsQuasicoherent →
    (Q A → Q C → Q B) ∧ (Q A → Q B → Q C) ∧ (Q B → Q C → Q A)

section CommonImage

variable {F G T : OModulePresheaf π}

/-- A module mapping into the sum of two images via one of its summands. -/
private def factorImage (a : Hom F T) (b : Hom G T)
    (inc : ∀ U, LinearMap.range (a.app U) ≤ LinearMap.range (b.app U)) : Hom F (im b) where
  app U := (a.app U).codRestrict _ fun x => inc U ⟨x, rfl⟩
  app_smul U t x := Subtype.ext (a.app_smul U t x)
  naturality h := LinearMap.ext fun x => Subtype.ext (a.naturality_apply h x)

private def sumImages (a : Hom F T) (b : Hom G T) : Hom (F.prod G) T where
  app U := (a.app U).coprod (b.app U)
  app_smul U r x := by
    change a.app U (r • x.1) + b.app U (r • x.2) = r • (a.app U x.1 + b.app U x.2)
    rw [a.app_smul, b.app_smul, smul_add]
  naturality h := LinearMap.ext fun x =>
    (congrArg₂ (· + ·) (a.naturality_apply h x.1) (b.naturality_apply h x.2)).trans
      (map_add (T.res h) _ _).symm

variable [IsLocallyNoetherian V] (Q : OModulePresheaf π → Prop) (rule : ClosedUnderSES Q)
    (Y : Closeds V)
    (small : ∀ M : OModulePresheaf π, M.IsCoherent → M.IsQuasicoherent →
      M.SupportedIn Y → Q M)

include rule small in
private theorem factor_iff (a : Hom F T) (b : Hom G T)
    (inc : ∀ U, LinearMap.range (a.app U) ≤ LinearMap.range (b.app U))
    (cf : F.IsCoherent) (qf : F.IsQuasicoherent)
    (ci : (im b).IsCoherent) (qi : (im b).IsQuasicoherent)
    (h : ∀ U : V.affineOpens, (U.val : Set V) ∩ Y = ∅ → Function.Bijective (a.app U.val)) :
    Q F ↔ Q (im b) := by
  let f := factorImage a b inc
  have kerFin : Q (ker f) := by
    refine small _ (isCoherent_ker f cf) (isQuasicoherent_ker f qf qi) ?_
    intro U hu
    have injective : Function.Injective (f.app U.val) :=
      fun _ _ eq => (h U hu).1 (congrArg Subtype.val eq)
    change Subsingleton ↥(LinearMap.ker (f.app U.val))
    rw [LinearMap.ker_eq_bot.mpr injective]
    infer_instance
  have cokerFin : Q (coker f) := by
    refine small _ (isCoherent_coker f ci) (isQuasicoherent_coker f qi qf) ?_
    intro U hu
    change Subsingleton ((im b).obj U.val ⧸ LinearMap.range (f.app U.val))
    apply Submodule.Quotient.subsingleton_iff.mpr
    apply LinearMap.range_eq_top.mpr
    intro z
    obtain ⟨x, hx⟩ := (h U hu).2 z.val
    exact ⟨x, Subtype.ext hx⟩
  have src := rule _ _ _ ⟨(kerImSES f).toAffSES⟩
    (isCoherent_ker f cf) (isQuasicoherent_ker f qf qi) cf qf
    (isCoherent_im f cf) (isQuasicoherent_im f qf qi)
  have dst := rule _ _ _ ⟨(imCokerSES f).toAffSES⟩
    (isCoherent_im f cf) (isQuasicoherent_im f qf qi) ci qi
    (isCoherent_coker f ci) (isQuasicoherent_coker f qi qf)
  exact ⟨fun hF => dst.1 (src.2.1 kerFin hF) cokerFin,
    fun hB => src.1 kerFin (dst.2.2 hB cokerFin)⟩

include rule small in
private theorem compare_images (a : Hom F T) (b : Hom G T)
    (cf : F.IsCoherent) (qf : F.IsQuasicoherent) (cg : G.IsCoherent) (qg : G.IsQuasicoherent)
    (qt : T.IsQuasicoherent)
    (h : ∀ U : V.affineOpens, (U.val : Set V) ∩ Y = ∅ →
      Function.Bijective (a.app U.val) ∧ Function.Bijective (b.app U.val)) :
    Q F ↔ Q G := by
  let s := sumImages a b
  have ci := isCoherent_im s (isCoherent_prod cf cg)
  have qi := isQuasicoherent_im s (isQuasicoherent_prod qf qg) qt
  have left (U) : LinearMap.range (a.app U) ≤ LinearMap.range (s.app U) := by
    rintro _ ⟨x, rfl⟩
    exact ⟨(x, 0), (congrArg (a.app U x + ·) (map_zero (b.app U))).trans (add_zero _)⟩
  have right (U) : LinearMap.range (b.app U) ≤ LinearMap.range (s.app U) := by
    rintro _ ⟨x, rfl⟩
    exact ⟨(0, x), (congrArg (· + b.app U x) (map_zero (a.app U))).trans (zero_add _)⟩
  exact (factor_iff Q rule Y small a s left cf qf ci qi fun U hu => (h U hu).1).trans
    (factor_iff Q rule Y small b s right cg qg ci qi fun U hu => (h U hu).2).symm

end CommonImage

section Frames

private def cut (F : OModulePresheaf π) (W : V.Opens) : Hom F (F.restrOpen W) where
  app _ := F.res inf_le_left
  app_smul _ a x := F.res_smul inf_le_left a x
  naturality h := (F.res_comp inf_le_left h).symm.trans
    (F.res_comp (inf_le_inf_right W h) inf_le_left)

end Frames

open GenericFrame

theorem forall_pushforward_of_isIntegral
    {R : Type u} [CommRing R] [IsNoetherianRing R] {V : Scheme.{u}} (π : V ⟶ Spec (.of R))
      [IsProper π]
    (Z₀ : Closeds V) (hZ₀ : (Z₀ : Set V).Nonempty)
    (hint : IsIntegral (Scheme.IdealSheafData.vanishingIdeal Z₀).subscheme)
    (Q : OModulePresheaf π → Prop)
    (h0 : ∀ G : OModulePresheaf π, (∀ U : V.affineOpens, Subsingleton (G.obj U.val)) → Q G)
    (hext : ClosedUnderSES Q)
    (hO : Q (OModulePresheaf.pushforwardUnit π (Scheme.IdealSheafData.vanishingIdeal
      Z₀).subschemeι))
    (ih : ∀ Y' < Z₀, ∀ G : OModulePresheaf π, G.IsCoherent → G.IsQuasicoherent → G.SupportedIn Y' →
      Q G)
    (H : OModulePresheaf ((Scheme.IdealSheafData.vanishingIdeal Z₀).subschemeι ≫ π))
    (hc : (OModulePresheaf.pushforward π (Scheme.IdealSheafData.vanishingIdeal Z₀).subschemeι
      H).IsCoherent)
    (hq : (OModulePresheaf.pushforward π (Scheme.IdealSheafData.vanishingIdeal Z₀).subschemeι
      H).IsQuasicoherent) :
    Q (pushforward π (Scheme.IdealSheafData.vanishingIdeal Z₀).subschemeι H) := by
  have : IsNoetherian V := LocallyOfFiniteType.isNoetherian π
  let i := (Scheme.IdealSheafData.vanishingIdeal Z₀).subschemeι
  let O := pushforwardUnit π i
  have co : O.IsCoherent := isCoherent_pushforward i (unit (i ≫ π)) (isCoherent_unit (i ≫ π))
  have qo : O.IsQuasicoherent :=
    isQuasicoherent_pushforward i (unit (i ≫ π)) (isQuasicoherent_unit (i ≫ π))
  let F := pushforward π i H
  obtain ⟨D, f, ⟨p, hp, hz⟩, r, v, basis⟩ :=
    exists_basicOpen_sections_free_of_isIntegral π hZ₀ hint H hc hq
  let W := V.basicOpen f
  let Y : Closeds V := ⟨(Z₀ : Set V) \ W, Z₀.isClosed'.sdiff W.is_open'⟩
  have lt : Y < Z₀ := ⟨fun _ h => h.1, fun le => (le hz).2 hp⟩
  have aff (U : V.affineOpens) : IsAffineOpen (U.val ⊓ W) :=
    AlgebraicGeometry.isAffineOpen_inf_of_isSeparated π U.property (D.property.basicOpen f)
  refine (compare_images Q hext Y (ih Y lt) (cut F W) (frameMap i H v W (V.basicOpen_le f))
    hc hq (isCoherent_pow r co) (isQuasicoherent_pow r qo)
    (isQuasicoherent_restrOpen W aff hq) ?_).mpr ?_
  · intro U disjoint
    have eq : i ⁻¹ᵁ (U.val ⊓ W) = i ⁻¹ᵁ U.val := by
      apply le_antisymm ((Opens.map i.base).monotone inf_le_left)
      intro x hx
      refine ⟨hx, Classical.byContradiction fun out => ?_⟩
      have mem : i x ∈ Z₀ := by
        change i.base x ∈ (Z₀ : Set V)
        rw [← Scheme.IdealSheafData.coe_support_vanishingIdeal Z₀,
          ← Scheme.IdealSheafData.range_subschemeι]
        exact Set.mem_range_self _
      exact Set.eq_empty_iff_forall_notMem.mp disjoint (i x) ⟨hx, mem, out⟩
    have same := unchanged ((unit (i ≫ π)).pow r) ((Opens.map i.base).monotone
      (inf_le_left : U.val ⊓ W ≤ U.val)) eq
    exact ⟨unchanged H ((Opens.map i.base).monotone inf_le_left) eq,
      (basis _ inf_le_right (aff U)).comp same⟩
  · have powers (n : ℕ) : Q (O.pow n) := by
      induction n with
      | zero => exact h0 _ fun _ => ⟨fun x y => funext fun j => j.elim0⟩
      | succ n step =>
        exact (hext _ _ _ ⟨AffSES.powSucc O n⟩ (isCoherent_pow n co)
          (isQuasicoherent_pow n qo) (isCoherent_pow (n + 1) co)
          (isQuasicoherent_pow (n + 1) qo) co qo).1 step hO
    exact powers r

theorem cechFinite_pushforward_of_isIntegral_of_ih
    {R : Type u} [CommRing R] [IsNoetherianRing R] {V : Scheme.{u}} (π : V ⟶ Spec (.of R))
      [IsProper π]
    (K : V.OrderedAffineCover) {Z₀ : TopologicalSpace.Closeds V} (hZ₀ : (Z₀ : Set V).Nonempty)
    (hint : IsIntegral (Scheme.IdealSheafData.vanishingIdeal Z₀).subscheme)
    (hO : (OModulePresheaf.pushforwardUnit π (Scheme.IdealSheafData.vanishingIdeal
      Z₀).subschemeι).CechFinite K)
    (ih : ∀ Y' < Z₀, ∀ G : OModulePresheaf π, G.IsCoherent → G.IsQuasicoherent → G.SupportedIn Y' →
      G.CechFinite K)
    (H : OModulePresheaf ((Scheme.IdealSheafData.vanishingIdeal Z₀).subschemeι ≫ π))
    (hc : (OModulePresheaf.pushforward π (Scheme.IdealSheafData.vanishingIdeal Z₀).subschemeι
      H).IsCoherent)
    (hq : (OModulePresheaf.pushforward π (Scheme.IdealSheafData.vanishingIdeal Z₀).subschemeι
      H).IsQuasicoherent) :
    (OModulePresheaf.pushforward π (Scheme.IdealSheafData.vanishingIdeal Z₀).subschemeι
      H).CechFinite K := by
  refine forall_pushforward_of_isIntegral π Z₀ hZ₀ hint
    (fun M => M.CechFinite K) ?_ ?_ hO ih H hc hq
  · intro G h
    refine G.cechFinite_of_subsingleton_cochain K fun q => ⟨fun a b => funext fun s => ?_⟩
    exact @Subsingleton.elim _ (h (K.affineInter π s)) (a s) (b s)
  · rintro _ _ _ ⟨S⟩ _ _ _ _ _ _
    exact ⟨cechFinite_of_affSES_mid S K, cechFinite_of_affSES_right S K,
      cechFinite_of_affSES_left S K⟩

end

end AlgebraicGeometry.OModulePresheaf

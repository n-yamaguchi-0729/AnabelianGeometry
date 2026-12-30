/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyInjective
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
public import Mathlib.AlgebraicGeometry.Noetherian
import StacksFrontier.AlgebraicGeometry.Morphisms.FlatMorphisms.GenericFlatness
import StacksFrontier.AlgebraicGeometry.CoherentOfFiniteType.Basis
public import Mathlib.AlgebraicGeometry.PullbackCarrier
public import Mathlib.AlgebraicGeometry.ResidueField
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
public import Mathlib.LinearAlgebra.TensorProduct.RightExactness
public import Mathlib.RingTheory.Filtration
public import Mathlib.RingTheory.Flat.Localization
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.Topology.NoetherianSpace
public import Mathlib.Tactic.Choose
public import Mathlib.Tactic.Push
public import Nyll.SchemeTheory.Affine.SpecFlatBaseChangeSections
import Nyll.SchemeTheory.Affine.ClosedBaseChangeSections
public import StacksFrontier.Algebra.Category.Ring.Epi.GenericFlatness.GenericFinitePresentation

/-! # Formal neighborhoods, rigidity and generic flatness -/

@[expose] public section

namespace AlgebraicGeometry

open CategoryTheory TopologicalSpace

universe u

private theorem bound_equations {R : Type u} [CommRing R] [IsNoetherianRing R]
    {I : Type*} (degree : I → ℕ) (e : I → R) :
    ∃ N, ∀ J : Ideal R, (∀ i, degree i ≤ N → e i ∈ J) → ∀ i, e i ∈ J := by
  classical
  have finite : (Ideal.span (Set.range e)).FG := Ideal.fg_of_isNoetherianRing _
  obtain ⟨t, sub, gen⟩ := (Submodule.fg_span_iff_fg_span_finset_subset (Set.range e)).mp finite
  choose pick eq using fun r : t => Set.mem_range.mp (sub r.property)
  obtain ⟨N, bound⟩ := (Set.finite_range (fun r => degree (pick r))).bddAbove
  refine ⟨N, fun J kills i => ?_⟩
  have contains : Ideal.span (Set.range e) ≤ J := by
    rw [show Ideal.span (Set.range e) = Ideal.span (t : Set R) from gen]
    apply Ideal.span_le.mpr
    intro r hr
    rw [← show e (pick ⟨r, hr⟩) = r from eq ⟨r, hr⟩]
    exact kills (pick ⟨r, hr⟩) (bound ⟨⟨r, hr⟩, rfl⟩)
  exact contains (Ideal.subset_span (Set.mem_range_self i))

private theorem bound_global {G : Scheme.{u}} [IsNoetherian G] {I : Type*}
    (degree : I → ℕ) (e : I → Γ(G, ⊤)) :
    ∃ N, ∀ {T : Scheme.{u}} (x : T ⟶ G),
      (∀ i, degree i ≤ N → x.appTop (e i) = 0) → ∀ i, x.appTop (e i) = 0 := by
  let C := G.affineCover.finiteSubcover
  let U (j : C.I₀) : G.affineOpens := ⟨(C.f j).opensRange, isAffineOpen_opensRange (C.f j)⟩
  let res (j : C.I₀) (i : I) := G.presheaf.map (homOfLE (le_top : (U j).val ≤ ⊤)).op (e i)
  have noetherian (j) : IsNoetherianRing Γ(G, U j) := IsLocallyNoetherian.component_noetherian _
  choose m hm using fun j => @bound_equations _ _ (noetherian j) I degree (res j)
  obtain ⟨N, bound⟩ := (Set.finite_range m).bddAbove
  refine ⟨N, fun {T} x vanishes i => ?_⟩
  apply TopCat.Presheaf.IsSheaf.section_ext T.IsSheaf
  intro t _
  obtain ⟨j, mem⟩ := Opens.mem_iSup.mp (show x t ∈ ⨆ j, (C.f j).opensRange by
    rw [C.iSup_opensRange]
    trivial)
  let V := (U j).val
  refine ⟨x ⁻¹ᵁ V, le_top, mem, ?_⟩
  have nat (k : I) : x.app V (res j k) =
      T.presheaf.map (homOfLE (le_top : x ⁻¹ᵁ V ≤ ⊤)).op (x.appTop (e k)) :=
    congrArg (fun g => g.hom (e k)) (x.naturality (homOfLE (le_top : V ≤ ⊤)).op)
  rw [map_zero, ← nat]
  refine hm j (RingHom.ker (x.app V).hom) ?_ i
  intro k hk
  rw [RingHom.mem_ker]
  change x.app V (res j k) = 0
  rw [nat, vanishes k (hk.trans (bound (Set.mem_range_self j))), map_zero]

theorem exists_forall_generalLinearGroup_eq_one_of_forall_le_of_isNoetherian
    {G : Scheme.{u}} [IsNoetherian G] (d : ℕ → ℕ)
    (ρ : ∀ (n : ℕ) {T : Scheme.{u}}, (T ⟶ G) → GL (Fin (d n)) Γ(T, ⊤))
    (hρ : ∀ (n : ℕ) {T T' : Scheme.{u}} (ψ : T' ⟶ T) (x : T ⟶ G),
      ρ n (ψ ≫ x) = Matrix.GeneralLinearGroup.map ψ.appTop.hom (ρ n x)) :
    ∃ N : ℕ, ∀ {T : Scheme.{u}} (x : T ⟶ G), (∀ n ≤ N, ρ n x = 1) → ∀ n, ρ n x = 1 := by
  let I := Σ n, Fin (d n) × Fin (d n)
  let e (i : I) : Γ(G, ⊤) :=
    (ρ i.1 (𝟙 G)) i.2.1 i.2.2 - (1 : GL (Fin (d i.1)) Γ(G, ⊤)) i.2.1 i.2.2
  obtain ⟨N, test⟩ := bound_global (G := G) (fun i : I => i.1) e
  refine ⟨N, fun {T} x first n => ?_⟩
  have value (m) (a b : Fin (d m)) : x.appTop (e ⟨m, a, b⟩) = 0 ↔
      (ρ m x) a b = (1 : GL (Fin (d m)) Γ(T, ⊤)) a b := by
    have natural := hρ m x (𝟙 G)
    rw [Category.comp_id] at natural
    unfold e
    change x.appTop.hom ((ρ m (𝟙 G)) a b - (1 : GL (Fin (d m)) Γ(G, ⊤)) a b) = 0 ↔ _
    rw [map_sub, sub_eq_zero, natural]
    exact iff_of_eq (congrArg
      (fun M : GL (Fin (d m)) Γ(T, ⊤) => (Matrix.GeneralLinearGroup.map x.appTop.hom
        (ρ m (𝟙 G))) a b = M a b) (map_one (Matrix.GeneralLinearGroup.map x.appTop.hom)))
  apply Units.ext
  ext a b
  apply (value n a b).mp
  apply test x
  rintro ⟨m, j, k⟩ le
  exact (value m j k).mpr (by rw [first m le])

end AlgebraicGeometry

section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite

universe u

private theorem section_cartesian {X S B : Scheme.{u}} (x : X ⟶ B) (s : S ⟶ B)
    (σ : B ⟶ S) (hs : σ ≫ s = 𝟙 B) (r : X ⟶ pullback x s)
    (h₁ : r ≫ pullback.fst x s = 𝟙 X) (h₂ : r ≫ pullback.snd x s = x ≫ σ) :
    IsPullback r x (pullback.snd x s) σ := by
  refine IsPullback.of_right (h₁₂ := pullback.fst x s) (v₁₃ := x) (h₂₂ := s)
    ?_ h₂ (IsPullback.of_hasPullback x s)
  rw [h₁, hs]
  exact IsPullback.id_horiz x

namespace AbelianVarieties.NOSProofs.InfinitesimalSections
namespace AlgebraicGeometry.InfinitesimallyConstantH1

variable {k : Type u} [Field k]

theorem fst_injective_of_section {X S : Scheme.{u}} (x : X ⟶ Spec (CommRingCat.of k))
    (s : S ⟶ Spec (CommRingCat.of k)) (σ : Spec (CommRingCat.of k) ⟶ S) (hσ : σ ≫ s = 𝟙 _)
    [Subsingleton ↥S] : Function.Injective (pullback.fst x s) := by
  let r := pullback.lift (𝟙 X) (x ≫ σ) (show 𝟙 X ≫ x = (x ≫ σ) ≫ s by
    rw [Category.id_comp, Category.assoc, hσ, Category.comp_id])
  have left : r ≫ pullback.fst x s = 𝟙 X := pullback.lift_fst _ _ _
  have : Surjective r := MorphismProperty.of_isPullback (P := @Surjective)
    (section_cartesian x s σ hσ r left (pullback.lift_snd _ _ _)).flip
    (show Surjective σ from ⟨Function.surjective_to_subsingleton _⟩)
  intro u v
  obtain ⟨a, rfl⟩ := r.surjective u
  obtain ⟨b, rfl⟩ := r.surjective v
  rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, left]
  exact fun h => congrArg r h

theorem subsingleton_primeSpectrum_quotient (O : Type u) [CommRing O] [IsLocalRing O] (n : ℕ) :
    Subsingleton (PrimeSpectrum (O ⧸ IsLocalRing.maximalIdeal O ^ n)) := by
  let m := IsLocalRing.maximalIdeal O
  let q := Ideal.Quotient.mk (m ^ n)
  have range : Set.range (PrimeSpectrum.comap q) ⊆ PrimeSpectrum.zeroLocus (m : Set O) := by
    rw [range_comap_of_surjective _ q Ideal.Quotient.mk_surjective, Ideal.mk_ker]
    exact (PrimeSpectrum.zeroLocus_subset_zeroLocus_iff _ _).mpr
      fun a ha => ⟨n, Ideal.pow_mem_pow ha n⟩
  have unique {x : PrimeSpectrum O} (h : x ∈ PrimeSpectrum.zeroLocus (m : Set O)) :
      m = x.asIdeal := (IsLocalRing.maximalIdeal.isMaximal O).eq_of_le x.isPrime.ne_top h
  constructor
  intro a b
  apply PrimeSpectrum.comap_injective_of_surjective q Ideal.Quotient.mk_surjective
  exact PrimeSpectrum.ext ((unique (range ⟨a, rfl⟩)).symm.trans (unique (range ⟨b, rfl⟩)))

end AlgebraicGeometry.InfinitesimallyConstantH1
end AbelianVarieties.NOSProofs.InfinitesimalSections

namespace AlgebraicGeometry

open AbelianVarieties.NOSProofs.InfinitesimalSections.AlgebraicGeometry.InfinitesimallyConstantH1

private theorem global_kernel_nilpotent {X Y : Scheme.{u}} (r : Y ⟶ X) (n : ℕ)
    (localKer : ∀ U : X.Opens, IsAffineOpen U → RingHom.ker (r.app U).hom ^ n = ⊥) :
    RingHom.ker r.appTop.hom ^ n = ⊥ := by
  apply le_bot_iff.mp
  intro z hz
  apply Ideal.mem_bot.mpr
  apply TopCat.Presheaf.IsSheaf.section_ext X.IsSheaf
  intro x hx
  obtain ⟨U, aff, mem, sub⟩ := exists_isAffineOpen_mem_and_subset (X := X) (U := ⊤) hx
  refine ⟨U, sub, mem, ?_⟩
  let res := X.presheaf.map (homOfLE sub).op
  have incl : (RingHom.ker r.appTop.hom).map res.hom ≤ RingHom.ker (r.app U).hom := by
    apply Ideal.map_le_iff_le_comap.mpr
    intro t ht
    have eq : r.app U (res t) =
        Y.presheaf.map (homOfLE (le_top : r ⁻¹ᵁ U ≤ ⊤)).op (r.appTop t) :=
      congrArg (fun f => f.hom t) (r.naturality (homOfLE sub).op)
    rw [show r.appTop t = 0 from ht, map_zero] at eq
    exact eq
  have h := Ideal.pow_right_mono incl n
  rw [← Ideal.map_pow, localKer U aff] at h
  rw [map_zero]
  exact Ideal.mem_bot.mp (h (Ideal.mem_map_of_mem res.hom hz))

/-- A morphism supported at one point admits a canonical map to its local spectrum. -/
private theorem through_stalk {X P : Scheme.{u}} (α : X ⟶ P) (x : P)
    (point : ∀ z, α z = x) : ∃ δ : X ⟶ Spec (P.presheaf.stalk x),
      δ ≫ P.fromSpecStalk x = α := by
  have sub (V : P.Opens) (mem : x ∈ V) : (⊤ : X.Opens) ≤ α ⁻¹ᵁ V :=
    fun z _ => show α z ∈ V from (point z).symm ▸ mem
  let D := (OpenNhds.inclusion x).op ⋙ P.presheaf
  let c : Cocone D :=
    { pt := Γ(X, ⊤)
      ι :=
        { app := fun V => α.appLE V.unop.val ⊤ (sub _ V.unop.property)
          naturality := by
            intro V W f
            erw [Functor.const_obj_map, Category.comp_id]
            exact α.map_appLE (sub _ W.unop.property) ((OpenNhds.inclusion x).op.map f) } }
  let a : P.presheaf.stalk x ⟶ Γ(X, ⊤) := colimit.desc D c
  refine ⟨X.toSpecΓ ≫ Spec.map a, ?_⟩
  obtain ⟨U, aff, mem, -⟩ := exists_isAffineOpen_mem_and_subset (X := P) (x := x) (U := ⊤) trivial
  have e : P.presheaf.germ U x mem ≫ a = α.appLE U ⊤ (sub U mem) :=
    colimit.ι_desc c (op ⟨U, mem⟩)
  have : IsIso (⊤ : X.Opens).ι := inferInstanceAs (IsIso X.topIso.hom)
  apply (cancel_epi (⊤ : X.Opens).ι).mp
  rw [← aff.fromSpecStalk_eq_fromSpecStalk mem]
  simp only [IsAffineOpen.fromSpecStalk, Category.assoc, ← Spec.map_comp_assoc, e]
  rw [← Category.assoc, ← Scheme.Opens.toSpecΓ_top, Scheme.Opens.toSpecΓ_SpecMap_appLE_assoc,
    aff.toSpecΓ_fromSpec, Scheme.Hom.resLE_comp_ι]

private theorem nilOfSection {k : Type u} [Field k] {O : CommRingCat.{u}}
    (m : Ideal O) (n : ℕ) (q : O ⟶ CommRingCat.of (O ⧸ m ^ n))
    (hq : q = CommRingCat.ofHom (Ideal.Quotient.mk (m ^ n)))
    {Y : Scheme.{u}} (y : Y ⟶ Spec (.of k))
    (g : Spec (.of (O ⧸ m ^ n)) ⟶ Spec (.of k))
    (σ : Spec (.of k) ⟶ Spec (.of (O ⧸ m ^ n))) (right : σ ≫ g = 𝟙 _)
    (ι : Y ⟶ pullback y g) (cart : IsPullback ι y (pullback.snd y g) σ)
    (ev : ∀ b : CommRingCat.of (O ⧸ m ^ n) ⟶ CommRingCat.of k,
      Spec.map b = σ → RingHom.ker (q ≫ b).hom = m) :
    RingHom.ker ι.appTop.hom ^ n = ⊥ := by
    subst q
    let q : O ⟶ CommRingCat.of (O ⧸ m ^ n) := CommRingCat.ofHom (Ideal.Quotient.mk (m ^ n))
    obtain ⟨b, hb⟩ := Spec.map_surjective σ
    obtain ⟨a, ha⟩ := Spec.map_surjective g
    have split : a ≫ b = 𝟙 _ := by
      apply Spec.map_injective
      rw [Spec.map_comp, hb, ha, right, Spec.map_id]
    have onto : Function.Surjective b.hom := fun t =>
      ⟨a.hom t, congrArg (fun f => f.hom t) split⟩
    have image : (RingHom.ker b.hom).comap q.hom = m := by
      rw [RingHom.comap_ker, ← CommRingCat.hom_comp, ev b hb]
    have zero : RingHom.ker b.hom ^ n = ⊥ := by
      have eq : ((RingHom.ker b.hom).comap q.hom).map q.hom = RingHom.ker b.hom :=
        Ideal.map_comap_of_surjective q.hom Ideal.Quotient.mk_surjective _
      rw [image] at eq
      rw [← eq, ← Ideal.map_pow]
      exact Ideal.map_quotient_self _
    apply global_kernel_nilpotent
    intro U aff
    have sq : IsPullback ι y (pullback.snd y g) (Spec.map b) := hb.symm ▸ cart
    rw [Scheme.Hom.ker_app_of_closed_baseChange _ _ _ _ sq onto U aff,
      ← Ideal.map_pow, zero, Ideal.map_bot]

private theorem sectionPowerVanishes {k : Type u} [Field k] {O : CommRingCat.{u}}
    {Y Z : Scheme.{u}} (ι : Y ⟶ Z) (δ : Z ⟶ Spec O) (ε : O ⟶ CommRingCat.of k)
    (y : Y ⟶ Spec (.of k)) (onSection : ι ≫ δ = y ≫ Spec.map ε)
    (m : Ideal O) (ker : RingHom.ker ε.hom = m) (n : ℕ)
    (nil : RingHom.ker ι.appTop.hom ^ n = ⊥) :
    m ^ n ≤ RingHom.ker ((Scheme.ΓSpecIso O).inv ≫ δ.appTop).hom := by
  let f := (Scheme.ΓSpecIso O).inv ≫ δ.appTop
  have upper : m.map f.hom ≤ RingHom.ker ι.appTop.hom := by
    have eq : f ≫ ι.appTop = ε ≫ (Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ y.appTop := by
      dsimp only [f]
      rw [Category.assoc, ← Scheme.Hom.comp_appTop, onSection, Scheme.Hom.comp_appTop,
        ← Category.assoc, ← Scheme.ΓSpecIso_inv_naturality, Category.assoc]
    rw [Ideal.map_le_iff_le_comap, RingHom.comap_ker, ← CommRingCat.hom_comp, eq, ← ker]
    intro z hz
    change ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ y.appTop).hom (ε.hom z) = 0
    rw [show ε.hom z = 0 from hz, map_zero]
  have van : m ^ n ≤ RingHom.ker f.hom := by
    have bound := Ideal.pow_right_mono upper n
    rw [← Ideal.map_pow, nil, Ideal.map_le_iff_le_comap] at bound
    exact bound
  exact van

theorem exists_comp_specMap_quotient_maximalIdeal_pow_eq_of_section_comp_eq
    {k : Type u} [Field k] {P : Scheme.{u}} (p : P ⟶ Spec (CommRingCat.of k))
    (P₀ : Spec (CommRingCat.of k) ⟶ P) (hP₀ : P₀ ≫ p = 𝟙 _) (n : ℕ)
    (jn : Spec (CommRingCat.of (P.presheaf.stalk (P₀.base (show Spec (CommRingCat.of k) from
        IsLocalRing.closedPoint k)) ⧸
        IsLocalRing.maximalIdeal (P.presheaf.stalk (P₀.base (show Spec (CommRingCat.of k) from
            IsLocalRing.closedPoint k))) ^ n)) ⟶ P)
    (hjn : jn = Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk
      (IsLocalRing.maximalIdeal (P.presheaf.stalk
        (P₀.base (show Spec (CommRingCat.of k) from IsLocalRing.closedPoint k))) ^ n))) ≫
      P.fromSpecStalk _)
    (g : Spec (CommRingCat.of (P.presheaf.stalk (P₀.base (show Spec (CommRingCat.of k) from
        IsLocalRing.closedPoint k)) ⧸
        IsLocalRing.maximalIdeal (P.presheaf.stalk (P₀.base (show Spec (CommRingCat.of k) from
            IsLocalRing.closedPoint k))) ^ n)) ⟶
        Spec (CommRingCat.of k))
    (hg : jn ≫ p = g)
    (σ : Spec (CommRingCat.of k) ⟶
      Spec (CommRingCat.of (P.presheaf.stalk (P₀.base (show Spec (CommRingCat.of k) from
          IsLocalRing.closedPoint k)) ⧸
        IsLocalRing.maximalIdeal (P.presheaf.stalk (P₀.base (show Spec (CommRingCat.of k) from
            IsLocalRing.closedPoint k))) ^ n)))
    (hσ : σ ≫ jn = P₀)
    {Y : Scheme.{u}} (y : Y ⟶ Spec (CommRingCat.of k)) [CompactSpace ↥Y] [QuasiSeparatedSpace ↥Y]
    (ι : Y ⟶ pullback y g) (hι₁ : ι ≫ pullback.fst y g = 𝟙 Y)
    (hι₂ : ι ≫ pullback.snd y g = y ≫ σ)
    (α : pullback y g ⟶ P) (hα : ι ≫ α = y ≫ P₀) :
    ∃ β : pullback y g ⟶
        Spec (CommRingCat.of (P.presheaf.stalk (P₀.base (show Spec (CommRingCat.of k) from
            IsLocalRing.closedPoint k)) ⧸
          IsLocalRing.maximalIdeal (P.presheaf.stalk (P₀.base (show Spec (CommRingCat.of k) from
              IsLocalRing.closedPoint k))) ^ n)),
      β ≫ jn = α := by
  let x := P₀ (IsLocalRing.closedPoint k)
  let O := P.presheaf.stalk x
  let m := IsLocalRing.maximalIdeal O
  let q : O ⟶ CommRingCat.of (O ⧸ m ^ n) := CommRingCat.ofHom (Ideal.Quotient.mk (m ^ n))
  let ε : O ⟶ CommRingCat.of k := Scheme.stalkClosedPointTo P₀
  have ker : RingHom.ker ε.hom = m := by
    rw [RingHom.ker_eq_comap_bot, ← IsLocalRing.maximalIdeal_eq_bot (R := k)]
    exact IsLocalRing.maximalIdeal_comap ε.hom
  have factor : jn = Spec.map q ≫ P.fromSpecStalk x := hjn
  have right : σ ≫ g = 𝟙 _ := by rw [← hg, ← Category.assoc, hσ, hP₀]
  have cart := section_cartesian y g σ right ι hι₁ hι₂
  have : Subsingleton ↥(Spec (CommRingCat.of (O ⧸ m ^ n))) :=
    subsingleton_primeSpectrum_quotient O n
  have : Surjective ι := MorphismProperty.of_isPullback (P := @Surjective) cart.flip
    (show Surjective σ from ⟨Function.surjective_to_subsingleton _⟩)
  have point (z : ↥(Limits.pullback y g)) : α z = x := by
    obtain ⟨w, rfl⟩ := ι.surjective z
    rw [← Scheme.Hom.comp_apply, hα, Scheme.Hom.comp_apply]
    exact congrArg P₀ (Subsingleton.elim _ _)
  obtain ⟨δ, comm⟩ := through_stalk α x point
  have onSection : ι ≫ δ = y ≫ Spec.map ε := by
    apply (cancel_mono (P.fromSpecStalk x)).mp
    rw [Category.assoc, comm, hα, Category.assoc, Scheme.Spec_stalkClosedPointTo_fromSpecStalk]
  have nil : RingHom.ker ι.appTop.hom ^ n = ⊥ := by
    refine nilOfSection m n q rfl y g σ right ι cart ?_
    intro b hb
    have ev : q ≫ b = ε := by
      apply Spec.map_injective
      apply (cancel_mono (P.fromSpecStalk x)).mp
      rw [Spec.map_comp, Category.assoc, ← factor, hb, hσ,
        Scheme.Spec_stalkClosedPointTo_fromSpecStalk]
    rw [ev, ker]
  have van := sectionPowerVanishes ι δ ε y onSection m ker n nil
  exact ⟨δ.liftQuotient (m ^ n) van, by
    rw [factor, ← Category.assoc]
    unfold q
    erw [Scheme.Hom.liftQuotient_comp δ (m ^ n) van, comm]⟩

end AlgebraicGeometry

end

namespace AlgebraicGeometry

open CategoryTheory TopologicalSpace

universe u

private theorem shrink_kernel {X : Scheme.{u}} [IsLocallyNoetherian X]
    {V : X.Opens} (aff : IsAffineOpen V) (x : X) (hx : x ∈ V) :
    ∃ W : X.affineOpens, ∃ i : W.val ≤ V, x ∈ W.val ∧
      RingHom.ker (X.presheaf.germ V x hx).hom ≤
        RingHom.ker (X.presheaf.map (homOfLE i).op).hom := by
  classical
  have : IsNoetherianRing Γ(X, V) := IsLocallyNoetherian.component_noetherian ⟨V, aff⟩
  let I := RingHom.ker (X.presheaf.germ V x hx).hom
  obtain ⟨t, span⟩ := Ideal.fg_of_isNoetherianRing I
  have dies (r : t) : ∃ U : X.Opens, ∃ i : U ≤ V, x ∈ U ∧
      X.presheaf.map (homOfLE i).op r.val = 0 := by
    have hr : r.val ∈ I := span ▸ Ideal.subset_span r.property
    have value : X.presheaf.germ V x hx r.val = X.presheaf.germ V x hx 0 :=
      (show X.presheaf.germ V x hx r.val = 0 from hr).trans
        (map_zero (X.presheaf.germ V x hx).hom).symm
    obtain ⟨U, mem, i, j, eq⟩ := X.presheaf.germ_eq x hx hx r.val 0 value
    exact ⟨U, leOfHom i, mem, eq.trans (map_zero (X.presheaf.map j.op).hom)⟩
  choose U sub hit van using dies
  let D : X.Opens := ⟨⋂ r, (U r : Set X), isOpen_iInter_of_finite fun r => (U r).isOpen⟩
  obtain ⟨W, hW, mem, le⟩ := exists_isAffineOpen_mem_and_subset (X := X)
    (x := x) (U := V ⊓ D) ⟨hx, Set.mem_iInter.mpr hit⟩
  refine ⟨⟨W, hW⟩, le.trans inf_le_left, mem, ?_⟩
  rw [show RingHom.ker (X.presheaf.germ V x hx).hom = Ideal.span (t : Set Γ(X, V)) from span.symm]
  apply Ideal.span_le.mpr
  intro r hr
  let k : t := ⟨r, hr⟩
  have wk : W ≤ U k := fun y hy => Set.mem_iInter.mp (le hy).2 k
  have eq : X.presheaf.map (homOfLE (le.trans inf_le_left : W ≤ V)).op =
      X.presheaf.map (homOfLE (sub k)).op ≫ X.presheaf.map (homOfLE wk).op := by
    rw [← Functor.map_comp]
    rfl
  change (X.presheaf.map (homOfLE (le.trans inf_le_left : W ≤ V)).op).hom k.val = 0
  rw [eq, CommRingCat.comp_apply, van, map_zero]

theorem exists_mem_and_iota_comp_eq_of_forall_specMap_quotient_maximalIdeal_pow_comp_eq
    {X Y : Scheme.{u}} [IsLocallyNoetherian X] (f g : X ⟶ Y) (x : X)
    (h : ∀ n : ℕ,
      Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk
          (IsLocalRing.maximalIdeal (X.presheaf.stalk x) ^ n))) ≫ X.fromSpecStalk x ≫ f =
        Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk
          (IsLocalRing.maximalIdeal (X.presheaf.stalk x) ^ n))) ≫ X.fromSpecStalk x ≫ g) :
    ∃ U : X.Opens, x ∈ U ∧ U.ι ≫ f = U.ι ≫ g := by
  let A := X.presheaf.stalk x
  let m := IsLocalRing.maximalIdeal A
  have through : X.fromSpecResidueField x ≫ f = X.fromSpecResidueField x ≫ g := by
    have one := h 1
    rw [pow_one] at one
    simpa only [Scheme.fromSpecResidueField, Category.assoc] using! one
  have same : f x = g x := by
    have eq := congrArg (fun a : Spec (X.residueField x) ⟶ Y =>
      a (IsLocalRing.closedPoint (X.residueField x))) through
    erw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, Scheme.fromSpecResidueField_apply] at eq
    erw [Scheme.Hom.comp_apply, Scheme.fromSpecResidueField_apply] at eq
    exact eq
  obtain ⟨V, affV, inside, -⟩ := exists_isAffineOpen_mem_and_subset
    (X := Y) (U := ⊤) (x := f x) trivial
  obtain ⟨U, affU, mem, le⟩ := exists_isAffineOpen_mem_and_subset
    (X := X) (U := f ⁻¹ᵁ V ⊓ g ⁻¹ᵁ V) (x := x) ⟨inside, show g x ∈ V from same ▸ inside⟩
  let i : U ≤ f ⁻¹ᵁ V := le.trans inf_le_left
  let j : U ≤ g ⁻¹ᵁ V := le.trans inf_le_right
  let germ := X.presheaf.germ U x mem
  have equal (n : ℕ) :
      f.appLE V U i ≫ germ ≫ CommRingCat.ofHom (Ideal.Quotient.mk (m ^ n)) =
      g.appLE V U j ≫ germ ≫ CommRingCat.ofHom (Ideal.Quotient.mk (m ^ n)) := by
    apply Spec.map_injective
    apply (cancel_mono affV.fromSpec).mp
    simp only [Spec.map_comp, Category.assoc,
      IsAffineOpen.SpecMap_appLE_fromSpec f affV affU i,
      IsAffineOpen.SpecMap_appLE_fromSpec g affV affU j]
    have factor : Spec.map germ ≫ affU.fromSpec = X.fromSpecStalk x :=
      affU.fromSpecStalk_eq_fromSpecStalk mem
    erw [Spec.map_comp]
    simp only [← Category.assoc]
    simp only [Category.assoc, reassoc_of% factor]
    exact h n
  obtain ⟨W, sub, hw, kills⟩ := shrink_kernel affU x mem
  have res : f.appLE V W.val (sub.trans i) = g.appLE V W.val (sub.trans j) := by
    rw [← Scheme.Hom.appLE_map f i (homOfLE sub).op, ← Scheme.Hom.appLE_map g j (homOfLE sub).op]
    ext r
    change (X.presheaf.map (homOfLE sub).op).hom (f.appLE V U i r) =
      (X.presheaf.map (homOfLE sub).op).hom (g.appLE V U j r)
    rw [← sub_eq_zero, ← map_sub]
    apply kills
    change (X.presheaf.germ U x mem).hom (f.appLE V U i r - g.appLE V U j r) = 0
    rw [map_sub]
    apply Ideal.mem_bot.mp
    rw [← Ideal.iInf_pow_eq_bot_of_isLocalRing m (IsLocalRing.maximalIdeal.isMaximal A).ne_top]
    exact Ideal.mem_iInf.mpr fun n => Ideal.Quotient.eq.mp
      (congrArg (fun a => a.hom r) (equal n))
  refine ⟨W.val, hw, ?_⟩
  have eq := congrArg (fun k => Spec.map k ≫ affV.fromSpec) res
  erw [IsAffineOpen.SpecMap_appLE_fromSpec f affV W.property (sub.trans i),
    IsAffineOpen.SpecMap_appLE_fromSpec g affV W.property (sub.trans j),
    ← IsAffineOpen.isoSpec_inv_ι, Category.assoc, Category.assoc] at eq
  exact (cancel_epi W.property.isoSpec.inv).mp eq

end AlgebraicGeometry

namespace AlgebraicGeometry

universe u

open CategoryTheory CategoryTheory.Limits

theorem exists_nonempty_flat_preimage_iota_comp_of_isReduced_of_locallyOfFiniteType {X S :
    Scheme.{u}} (f : X ⟶ S) [IsLocallyNoetherian S] [IsReduced S] [Nonempty S]
    [LocallyOfFiniteType f] [QuasiCompact f] :
    ∃ U : S.Opens, (U : Set S).Nonempty ∧ Flat ((f ⁻¹ᵁ U).ι ≫ f) := by
  let F : X.Modules := SheafOfModules.unit X.ringCatSheaf
  have : F.IsQuasicoherent :=
    Stacks.AlgebraicGeometry.CoherentOfFiniteType.isQuasicoherent_unit (R := X.ringCatSheaf)
  have : F.IsFiniteType :=
    Stacks.AlgebraicGeometry.CoherentOfFiniteType.isFiniteType_unit (R := X.ringCatSheaf)
  obtain ⟨U, dense, flat, -⟩ := exists_dense_open_flat_finitePresentation f F
  refine ⟨U, dense.nonempty, ?_⟩
  rw [Scheme.Hom.resLE_eq_morphismRestrict] at flat
  rw [← morphismRestrict_ι]
  infer_instance

theorem eq_of_forall_specMap_quotient_maximalIdeal_pow_comp_eq_of_isSchemeTheoreticallyDominant
    {X Y Z : Scheme.{u}} [IsLocallyNoetherian X]
    (hX : ∀ U : X.Opens, (U : Set X).Nonempty → IsSchemeTheoreticallyDominant U.ι)
    (f g : X ⟶ Y) (s : Y ⟶ Z) [IsSeparated s] (hs : f ≫ s = g ≫ s) (x : X)
    (h : ∀ n : ℕ,
      Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk
          (IsLocalRing.maximalIdeal (X.presheaf.stalk x) ^ n))) ≫ X.fromSpecStalk x ≫ f =
        Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk
          (IsLocalRing.maximalIdeal (X.presheaf.stalk x) ^ n))) ≫ X.fromSpecStalk x ≫ g) :
    f = g := by
  obtain ⟨U, mem, agree⟩ :=
    exists_mem_and_iota_comp_eq_of_forall_specMap_quotient_maximalIdeal_pow_comp_eq f g x h
  have : IsSchemeTheoreticallyDominant U.ι := hX U ⟨x, mem⟩
  let pair := pullback.lift f g hs
  have diag : U.ι ≫ pair = (U.ι ≫ f) ≫ pullback.diagonal s := by
    apply pullback.hom_ext
    · simp only [pair, Category.assoc, pullback.lift_fst, pullback.diagonal_fst, Category.comp_id]
    · simp only [pair, Category.assoc, pullback.lift_snd, pullback.diagonal_snd, Category.comp_id]
      exact agree.symm
  have ker : (pullback.diagonal s).ker ≤ pair.ker := by
    have bound := Scheme.Hom.le_ker_comp (U.ι ≫ f) (pullback.diagonal s)
    rw [← diag, Scheme.Hom.ker_comp, U.ι.ker_eq_bot, Scheme.IdealSheafData.map_bot] at bound
    exact bound
  have fac := IsClosedImmersion.lift_fac (pullback.diagonal s) pair ker
  have left := congrArg (fun z => z ≫ pullback.fst s s) fac
  have right := congrArg (fun z => z ≫ pullback.snd s s) fac
  simp only [Category.assoc, pullback.diagonal_fst, pullback.diagonal_snd, Category.comp_id,
    pair, pullback.lift_fst, pullback.lift_snd] at left right
  exact left.symm.trans right

end AlgebraicGeometry

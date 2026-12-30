/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Geometry.Schemes.Kummer.UniqueLiftFromNormalizationKummer
import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
import Mathlib.FieldTheory.KummerPolynomial

/-! # The Kummer root on arbitrary trivializations

Schematic dominance detects equality of sections of the normalization.
This gives root gluing and transition identities, even over nonaffine
intersections. The lifting property descends on the test scheme.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

namespace AlgebraicGeometry.Kummer

section Pullback

variable {X Y Z : Scheme.{u}} {U V : X.Opens} {p : Y ⟶ X}
    {u : Γ(X, U)} {b : Γ(Y, ⊤)}

private abbrev Reads (p : Y ⟶ X) {U : X.Opens} (u : Γ(X, U)) (b : Γ(Y, ⊤)) : Prop :=
  p.app U u = Y.presheaf.map (homOfLE le_top).op b

private theorem smaller (h : Reads p u b) (i : V ≤ U) :
    Reads p (X.presheaf.map (homOfLE i).op u) b := by
  refine (ConcreteCategory.congr_hom (p.naturality (homOfLE i).op) u).trans ?_
  change Y.presheaf.map (homOfLE (p.preimage_mono i)).op (p.app U u) = _
  unfold Reads at h
  rw [h, ← CommRingCat.comp_apply, ← Functor.map_comp]
  rfl

private theorem read_along (h : Reads p u b) (a : Z ⟶ Y) :
    Reads (a ≫ p) u (a.appTop b) := by
  change a.app (p ⁻¹ᵁ U) (p.app U u) = _
  unfold Reads at h
  rw [h]
  exact ConcreteCategory.congr_hom
    (a.naturality (homOfLE (le_top : p ⁻¹ᵁ U ≤ ⊤)).op) b

private theorem read_on_cover {I : Type u} (D : I → X.Opens) (sub : ∀ i, D i ≤ U)
    (cov : U ≤ ⨆ i, D i)
    (h : ∀ i, Reads p (X.presheaf.map (homOfLE (sub i)).op u) b) : Reads p u b := by
  have full : p ⁻¹ᵁ U ≤ ⨆ i, p ⁻¹ᵁ D i := by
    rw [← Scheme.Hom.preimage_iSup]
    exact p.preimage_mono cov
  unfold Reads
  apply Y.sheaf.eq_of_locally_eq' (fun i => p ⁻¹ᵁ D i) _
    (fun i => homOfLE (p.preimage_mono (sub i))) full
  intro i
  refine (ConcreteCategory.congr_hom (p.naturality (homOfLE (sub i)).op) u).symm.trans
    ((h i).trans ?_)
  erw [← CommRingCat.comp_apply, ← Functor.map_comp]
  rfl

private theorem read_iff (i : V ≤ U) (full : p ⁻¹ᵁ V = ⊤) :
    Reads p (X.presheaf.map (homOfLE i).op u) b ↔ Reads p u b := by
  have inc : ⊤ ≤ p ⁻¹ᵁ U := full.ge.trans (p.preimage_mono i)
  unfold Reads
  rw [p.app_eq_restrict_iff full.ge, p.app_eq_restrict_iff inc,
    ← CommRingCat.comp_apply, Scheme.Hom.map_appLE]

end Pullback

private theorem refine_affine {X : Scheme.{u}} (U : X.Opens) :
    ∃ D : U → X.Opens, (∀ i, D i ≤ U) ∧ (∀ i, IsAffineOpen (D i)) ∧
      (∀ i, Nonempty (D i)) ∧ U ≤ ⨆ i, D i := by
  choose D aff mem sub using fun x : U => exists_isAffineOpen_mem_and_subset x.property
  exact ⟨D, sub, aff, fun x => ⟨⟨x, mem x⟩⟩,
    fun x hx => Opens.mem_iSup.mpr ⟨⟨x, hx⟩, mem ⟨x, hx⟩⟩⟩

section Sections

variable {X : Scheme.{u}} [IsIntegral X] {k : ℕ} {g : X.functionField}

private theorem generic_unique {U : X.Opens}
    {s t : Γ((genericMap k g).normalization, (genericMap k g).fromNormalization ⁻¹ᵁ U)}
    {b : RootAlgebra k g} (hs : HasGenericValue k g U s b) (ht : HasGenericValue k g U t b) :
    s = t := by
  let q := genericMap k g
  have : IsSchemeTheoreticallyDominant q.toNormalization := ⟨q.ker_toNormalization⟩
  exact q.toNormalization.app_injective _ (hs.trans ht.symm)

theorem regular_generic (k : ℕ) (g : X.functionField) {U : X.Opens} {a : X.functionField}
    {s : Γ(X, U)} (h : Scheme.RepresentsOn a s) :
    HasGenericValue k g U ((genericMap k g).fromNormalization.app U s)
      (algebraMap X.functionField (RootAlgebra k g) a) := by
  let q := genericMap k g
  let p := q.fromNormalization
  obtain ⟨D, sub, aff, ne, cover⟩ := refine_affine U
  have full : p ⁻¹ᵁ U ≤ ⨆ i, p ⁻¹ᵁ D i := by
    rw [← Scheme.Hom.preimage_iSup]
    exact p.preimage_mono cover
  refine read_on_cover (p := q.toNormalization) (fun i => p ⁻¹ᵁ D i)
    (fun i => p.preimage_mono (sub i)) full ?_
  intro i
  have := ne i
  let v := X.presheaf.map (homOfLE (sub i)).op s
  have val : X.germToFunctionField (D i) v = a := by
    obtain ⟨⟨y, hy⟩⟩ := ne i
    exact (X.algebraMap_germ_eq_germToFunctionField hy v).symm.trans
      (h.restrict (homOfLE (sub i)) y hy)
  have eq : q.normalization.presheaf.map (homOfLE (p.preimage_mono (sub i))).op
      (p.app U s) = p.app (D i) v :=
    (ConcreteCategory.congr_hom (p.naturality (homOfLE (sub i)).op) s).symm
  rw [eq]
  apply (hasGenericValue_iff k g (D i) (aff i) _ _).mpr
  let := (p.app (D i)).hom.toAlgebra
  rw [show p.app (D i) v = algebraMap Γ(X, D i) Γ(q.normalization, p ⁻¹ᵁ D i) v from rfl,
    AlgEquiv.commutes, ← val]
  rfl

private theorem scaled_power (k : ℕ) (g h : X.functionField) :
    scaled k g h ^ k = algebraMap X.functionField (RootAlgebra k g) (g / h ^ k) := by
  rw [scaled, mul_pow, root_X_pow_sub_C_pow, ← map_pow, div_eq_mul_inv, inv_pow, map_mul]
  exact mul_comm _ _

private theorem root_section {U : X.Opens} (hk : k ≠ 0) {h : X.functionField}
    {u : Γ(X, U)} (val : Scheme.RepresentsOn (g / h ^ k) u) :
    ∃ t, HasGenericValue k g U t (scaled k g h) := by
  let q := genericMap k g
  let p := q.fromNormalization
  let b := scaled k g h
  obtain ⟨D, sub, aff, ne, cover⟩ := refine_affine U
  have localRoot (i : U) : ∃ t, HasGenericValue k g (D i) t b := by
    have := ne i
    let v := X.presheaf.map (homOfLE (sub i)).op u
    have hv : X.germToFunctionField (D i) v = g / h ^ k := by
      obtain ⟨⟨x, hx⟩⟩ := ne i
      exact (X.algebraMap_germ_eq_germToFunctionField hx v).symm.trans
        (val.restrict (homOfLE (sub i)) x hx)
    have integ : _root_.IsIntegral Γ(X, D i) b := by
      apply IsIntegral.of_pow (Nat.pos_of_ne_zero hk : 0 < k)
      rw [show b ^ k = _ from scaled_power k g h, ← hv]
      exact isIntegral_algebraMap (R := Γ(X, D i)) (A := RootAlgebra k g) (x := v)
    let := ((genericMap k g).fromNormalization.app (D i)).hom.toAlgebra
    let E := coordinates k g (D i) (aff i)
    let r : integralClosure Γ(X, D i) (RootAlgebra k g) := ⟨b, integ⟩
    exact ⟨E.symm r, (hasGenericValue_iff k g _ (aff i) _ b).mpr
      (congrArg Subtype.val (E.apply_symm_apply r))⟩
  choose t ht using localRoot
  let W := fun i => p ⁻¹ᵁ D i
  have full : p ⁻¹ᵁ U ≤ ⨆ i, W i := by
    dsimp only [W]
    rw [← Scheme.Hom.preimage_iSup]
    exact p.preimage_mono cover
  have compatible : TopCat.Presheaf.IsCompatible q.normalization.presheaf W t := by
    intro i j
    exact generic_unique (U := D i ⊓ D j) (k := k) (g := g) (b := b)
      (smaller (p := q.toNormalization) (ht i) (inf_le_left : W i ⊓ W j ≤ W i))
      (smaller (p := q.toNormalization) (ht j) (inf_le_right : W i ⊓ W j ≤ W j))
  obtain ⟨T, res, _⟩ := q.normalization.sheaf.existsUnique_gluing' W (p ⁻¹ᵁ U)
    (fun i => homOfLE (p.preimage_mono (sub i))) full t compatible
  refine ⟨T, read_on_cover (p := q.toNormalization) W
    (fun i => p.preimage_mono (sub i)) full ?_⟩
  intro i
  rw [show q.normalization.presheaf.map (homOfLE (p.preimage_mono (sub i))).op T = t i from res i]
  exact ht i

/-- A scaled generic root extends to the normalization, with its power
identified on the entire inverse image of the open. -/
theorem exists_scaled_section {U : X.Opens} (hk : k ≠ 0) {h : X.functionField}
    {u : Γ(X, U)} (val : Scheme.RepresentsOn (g / h ^ k) u) :
    ∃ t, HasGenericValue k g U t (scaled k g h) ∧
      t ^ k = (genericMap k g).fromNormalization.app U u := by
  obtain ⟨t, eq⟩ := root_section hk val
  refine ⟨t, eq, generic_unique ?_ (regular_generic k g val)⟩
  rw [← scaled_power]
  unfold HasGenericValue at eq ⊢
  rw [map_pow, eq, map_pow, map_pow]

end Sections

section Descent

variable {X Y Z : Scheme.{u}} {U : X.Opens}

private abbrev Solves (π : Y ⟶ X) (T : Γ(Y, π ⁻¹ᵁ U))
    (z : Z ⟶ X) (τ : Γ(Z, ⊤)) (s : Z ⟶ Y) : Prop :=
  s ≫ π = z ∧ Reads s T τ

private theorem pull_solution {π : Y ⟶ X} {T : Γ(Y, π ⁻¹ᵁ U)}
    {z : Z ⟶ X} {τ : Γ(Z, ⊤)} {s : Z ⟶ Y} (sol : Solves π T z τ s)
    {A : Scheme.{u}} (p : A ⟶ Z) :
    Solves π T (p ≫ z) (p.appTop τ) (p ≫ s) :=
  ⟨(Category.assoc _ _ _).trans (congrArg (p ≫ ·) sol.1), read_along sol.2 p⟩

private theorem descend_solutions (π : Y ⟶ X) (T : Γ(Y, π ⁻¹ᵁ U))
    (z : Z ⟶ X) (τ : Γ(Z, ⊤)) (C : Z.OpenCover)
    (localSol : ∀ i : C.I₀, ∀ (A : Scheme.{u}) (p : A ⟶ C.X i),
      ∃! s, Solves π T ((p ≫ C.f i) ≫ z) ((p ≫ C.f i).appTop τ) s) :
    ∃! s, Solves π T z τ s := by
  have atChart (i : C.I₀) : ∃! s, Solves π T (C.f i ≫ z) ((C.f i).appTop τ) s := by
    simpa only [Category.id_comp] using localSol i _ (𝟙 _)
  choose lifts hl using fun i => (atChart i).exists
  have agree : ∀ i j, pullback.fst (C.f i) (C.f j) ≫ lifts i =
      pullback.snd (C.f i) (C.f j) ≫ lifts j := by
    intro i j
    have triangle (a : C.I₀) {A : Scheme.{u}} (p : A ⟶ C.X a) :
        Solves π T ((p ≫ C.f a) ≫ z) ((p ≫ C.f a).appTop τ) (p ≫ lifts a) := by
      rw [Category.assoc]
      exact pull_solution (hl a) p
    apply (localSol i _ (pullback.fst (C.f i) (C.f j))).unique (triangle _ _)
    rw [pullback.condition]
    exact triangle _ _
  let s := C.glueMorphisms lifts agree
  have res (i : C.I₀) : C.f i ≫ s = lifts i := C.ι_glueMorphisms lifts agree i
  have base : s ≫ π = z := C.hom_ext _ _ fun i =>
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ π) (res i)).trans (hl i).1)
  refine ⟨s, ⟨base, ?_⟩, fun t ht => C.hom_ext _ _ fun i => ?_⟩
  · unfold Reads
    apply Scheme.OpenCover.ext_elem _ _ C
    intro i
    have he : Reads (C.f i ≫ s) T ((C.f i).appTop τ) := by
      rw [res i]
      exact (hl i).2
    exact he.trans (ConcreteCategory.congr_hom ((C.f i).naturality
      (homOfLE (le_top : s ⁻¹ᵁ (π ⁻¹ᵁ U) ≤ ⊤)).op) τ).symm
  · exact ((atChart i).unique (pull_solution ht (C.f i)) (hl i)).trans (res i).symm

end Descent

private theorem lift_over_open {X : Scheme.{u}} [IsIntegral X]
    (hnorm : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x))
    (k : ℕ) (g h : X.functionField) (hh : h ≠ 0)
    (hk : ∀ V : X.Opens, IsUnit (k : Γ(X, V))) {U : X.Opens}
    {u : Γ(X, U)} (unit : IsUnit u) (val : Scheme.RepresentsOn (g / h ^ k) u)
    {T : Γ((genericMap k g).normalization, (genericMap k g).fromNormalization ⁻¹ᵁ U)}
    (target : HasGenericValue k g U T (scaled k g h))
    (Z : Scheme.{u}) (z : Z ⟶ X) (hz : z ⁻¹ᵁ U = ⊤)
    (τ : Γ(Z, ⊤)) (root : Reads z u (τ ^ k)) :
    ∃! s, Solves (genericMap k g).fromNormalization T z τ s := by
  let π := (genericMap k g).fromNormalization
  obtain ⟨D, sub, aff, ne, cover⟩ := refine_affine U
  have full : IsOpenCover (fun i => z ⁻¹ᵁ D i) := by
    apply IsOpenCover.mk
    rw [← Scheme.Hom.preimage_iSup]
    exact top_unique (hz.ge.trans (z.preimage_mono cover))
  refine descend_solutions π T z τ (Z.openCoverOfIsOpenCover _ full) ?_
  intro i A p
  let l := p ≫ (z ⁻¹ᵁ D i).ι
  have small : (l ≫ z) ⁻¹ᵁ D i = ⊤ := by
    dsimp only [l]
    erw [Scheme.Hom.comp_preimage, Scheme.Hom.comp_preimage, Scheme.Opens.ι_preimage_self,
      Scheme.Hom.preimage_top]
  let a := X.presheaf.map (homOfLE (sub i)).op
  let b := (genericMap k g).normalization.presheaf.map (homOfLE (π.preimage_mono (sub i))).op
  have v : Reads (l ≫ z) (a u) (l.appTop τ ^ k) := by
    rw [← map_pow]
    exact read_along (smaller root (sub i)) l
  have gt : HasGenericValue k g (D i) (b T) (scaled k g h) :=
    smaller (p := (genericMap k g).toNormalization) target (π.preimage_mono (sub i))
  have uniq := existsUnique_lift_fromNormalization_kummer_of_isAffineOpen hnorm k g
    (D i) (aff i) (ne i) (hk _) (a u) (unit.map a.hom) h hh (val.restrict (homOfLE (sub i)))
    (b T) gt A (l ≫ z) small (l.appTop τ) (by rw [← map_pow]; exact v.symm)
  have equiv (s : A ⟶ (genericMap k g).normalization) (base : s ≫ π = l ≫ z) :
      Reads s (b T) (l.appTop τ) ↔ Reads s T (l.appTop τ) := by
    apply read_iff (π.preimage_mono (sub i))
    rw [← Scheme.Hom.comp_preimage, base, small]
  obtain ⟨s, ⟨base, eq⟩, unique⟩ := uniq
  exact ⟨s, ⟨base, (equiv s base).mp eq⟩, fun t ht =>
    unique t ⟨ht.1, (equiv t ht.1).mpr ht.2⟩⟩

end AlgebraicGeometry.Kummer

namespace AlgebraicGeometry

open Kummer

private theorem root_overlap {X : Scheme.{u}} [IsIntegral X]
    (hnorm : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x))
    (k : ℕ) (pos : 0 < k) (g : X.functionField) (hg : g ≠ 0)
    {r : ℕ} (U : Fin r → X.Opens) (h : Fin r → X.functionField) (hh : ∀ a, h a ≠ 0)
    (hdiv : ∀ a (x : X), x ∈ U a →
      g / h a ^ k ∈ (algebraMap (X.presheaf.stalk x) X.functionField).range ∧
      h a ^ k / g ∈ (algebraMap (X.presheaf.stalk x) X.functionField).range)
    (u : ∀ a, Γ(X, U a)) (val : ∀ a, Scheme.RepresentsOn (g / h a ^ k) (u a))
    (T : ∀ a, Γ((genericMap k g).normalization, (genericMap k g).fromNormalization ⁻¹ᵁ U a))
    (target : ∀ a, HasGenericValue k g (U a) (T a) (scaled k g (h a))) (a b : Fin r) :
    let π := (genericMap k g).fromNormalization
    let Y := (genericMap k g).normalization
    ∃ w : Γ(X, U a ⊓ U b),
        (∀ (x : X) (hx : x ∈ U a ⊓ U b),
          algebraMap (X.presheaf.stalk x) X.functionField (X.presheaf.germ (U a ⊓ U b) x hx w) = h
            b / h a) ∧
        X.presheaf.map (homOfLE inf_le_left).op (u a) = w ^ k * X.presheaf.map (homOfLE
          inf_le_right).op (u b) ∧
        Y.presheaf.map (homOfLE (π.preimage_mono inf_le_left)).op (T a) =
          π.app (U a ⊓ U b) w *
            Y.presheaf.map (homOfLE (π.preimage_mono inf_le_right)).op (T b) := by
  intro π Y
  let q := genericMap k g
  let L := RootAlgebra k g
  let W := U a ⊓ U b
  let d := h b / h a
  have ratio : d ^ k * (g / h b ^ k) = g / h a ^ k := by
    dsimp only [d]
    rw [div_pow, div_mul_div_comm, mul_comm (h b ^ k) g,
      mul_div_mul_right _ _ (pow_ne_zero _ (hh b))]
  have mem (x : X) (hx : x ∈ W) :
      d ∈ (algebraMap (X.presheaf.stalk x) X.functionField).range := by
    have := hnorm x
    have power : d ^ k ∈ (algebraMap (X.presheaf.stalk x) X.functionField).range := by
      have eq : d ^ k = g / h a ^ k * (h b ^ k / g) := by
        rw [← ratio, mul_assoc, show h b ^ k / g = (g / h b ^ k)⁻¹ from (inv_div _ _).symm,
          mul_inv_cancel₀ (div_ne_zero hg
          (pow_ne_zero _ (hh b))), mul_one]
      rw [eq]
      exact mul_mem (hdiv a x hx.1).1 (hdiv b x hx.2).2
    obtain ⟨v, eq⟩ := power
    apply IsIntegrallyClosed.exists_algebraMap_eq_of_isIntegral_pow pos
    rw [← eq]
    exact isIntegral_algebraMap
  obtain ⟨w, hw, _⟩ := Scheme.existsUnique_section_algebraMap_germ_eq_of_forall_mem_range W d mem
  refine ⟨w, hw, ((val a).restrict (homOfLE (inf_le_left : W ≤ U a))).unique ?_, ?_⟩
  · intro x hx
    rw [map_mul, map_mul, map_pow, map_pow, hw x hx, TopCat.Presheaf.germ_res_apply,
      val b x hx.2, ratio]
  · have gen : HasGenericValue k g W (π.app W w) (algebraMap X.functionField L d) :=
      regular_generic k g (show Scheme.RepresentsOn d w from hw)
    have left : HasGenericValue k g W
        (Y.presheaf.map (homOfLE (π.preimage_mono inf_le_left)).op (T a)) (scaled k g (h a)) :=
      smaller (p := q.toNormalization) (target a) (π.preimage_mono (inf_le_left : W ≤ U a))
    have right : HasGenericValue k g W
        (Y.presheaf.map (homOfLE (π.preimage_mono inf_le_right)).op (T b)) (scaled k g (h b)) :=
      smaller (p := q.toNormalization) (target b) (π.preimage_mono (inf_le_right : W ≤ U b))
    refine generic_unique left ?_
    have mul : scaled k g (h a) = algebraMap X.functionField L d * scaled k g (h b) := by
      dsimp only [scaled, d, L]
      rw [← mul_assoc, ← map_mul, div_eq_mul_inv, mul_comm (h b),
        mul_assoc (h a)⁻¹, mul_inv_cancel₀ (hh b), mul_one]
    unfold HasGenericValue at gen right ⊢
    rw [map_mul, gen, right, mul]
    simp only [map_mul]

theorem exists_root_fromNormalization_kummer_existsUnique_lift
    {R : Type u} [CommRing R]
    {X : Scheme.{u}} [IsIntegral X] (f : X ⟶ Spec (CommRingCat.of R))
    (hnorm : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x))
    (k : ℕ) (hk : IsUnit ((k : ℕ) : R))
    (g : X.functionField) (hg : g ≠ 0)
    (r : ℕ) (U : Fin r → X.Opens) (_hU : (⨆ a, U a) = ⊤) (h : Fin r → X.functionField) (hh : ∀ a, h
      a ≠ 0)
    (hdiv : ∀ a (x : X), x ∈ U a →
      g / h a ^ k ∈ (algebraMap (X.presheaf.stalk x) X.functionField).range ∧
      h a ^ k / g ∈ (algebraMap (X.presheaf.stalk x) X.functionField).range) :
    let π := (Spec.map (CommRingCat.ofHom (algebraMap X.functionField (AdjoinRoot (Polynomial.X ^ k
      - Polynomial.C g : Polynomial X.functionField)))) ≫
      X.fromSpecStalk (genericPoint X)).fromNormalization
    let Y := (Spec.map (CommRingCat.ofHom (algebraMap X.functionField (AdjoinRoot (Polynomial.X ^ k
      - Polynomial.C g : Polynomial X.functionField)))) ≫
      X.fromSpecStalk (genericPoint X)).normalization
    ∃ (u : ∀ a, Γ(X, U a)) (T : ∀ a, Γ(Y, π ⁻¹ᵁ (U a))),
      (∀ a (x : X) (hx : x ∈ U a),
        algebraMap (X.presheaf.stalk x) X.functionField (X.presheaf.germ (U a) x hx (u a)) = g / h
          a ^ k) ∧
      (∀ a, IsUnit (u a)) ∧
      (∀ a, T a ^ k = π.app (U a) (u a)) ∧
      (∀ a b, ∃ w : Γ(X, U a ⊓ U b),
        (∀ (x : X) (hx : x ∈ U a ⊓ U b),
          algebraMap (X.presheaf.stalk x) X.functionField (X.presheaf.germ (U a ⊓ U b) x hx w) = h
            b / h a) ∧
        X.presheaf.map (homOfLE inf_le_left).op (u a) = w ^ k * X.presheaf.map (homOfLE
          inf_le_right).op (u b) ∧
        Y.presheaf.map (homOfLE (π.preimage_mono inf_le_left)).op (T a) =
          π.app (U a ⊓ U b) w * Y.presheaf.map (homOfLE (π.preimage_mono inf_le_right)).op (T b)) ∧
      (∀ a (Z : Scheme.{u}) (z : Z ⟶ X), z ⁻¹ᵁ (U a) = ⊤ →
        ∀ τ : Γ(Z, ⊤), Z.presheaf.map (homOfLE le_top).op τ ^ k = z.app (U a) (u a) →
          ∃! s : Z ⟶ Y, s ≫ π = z ∧ s.app (π ⁻¹ᵁ (U a)) (T a) = Z.presheaf.map (homOfLE le_top).op
            τ) := by
  intro π Y
  have invertible (W : X.Opens) : IsUnit (k : Γ(X, W)) := by
    let b := (Scheme.ΓSpecIso (.of R)).inv ≫ f.appLE ⊤ W le_top
    simpa only [map_natCast] using hk.map b.hom
  have pos : 0 < k := by
    have : Nonempty (⊤ : X.Opens) := Nonempty.map (fun x : X => ⟨x, trivial⟩) inferInstance
    have : IsDomain Γ(X, ⊤) := IsIntegral.component_integral ⊤
    exact Nat.pos_of_ne_zero fun hz => (invertible ⊤).ne_zero (by rw [hz, Nat.cast_zero])
  have data (a : Fin r) := Scheme.exists_unit_section_algebraMap_germ_eq (U a) (g / h a ^ k)
    (div_ne_zero hg (pow_ne_zero _ (hh a))) (fun x hx => (hdiv a x hx).1)
    (fun x hx => by rw [inv_div]; exact (hdiv a x hx).2)
  choose u val unit using data
  choose T target powers using fun a => exists_scaled_section pos.ne' (val a)
  refine ⟨u, T, val, unit, powers, fun a b => ?_, fun a Z z hz τ hτ => ?_⟩
  · exact root_overlap hnorm k pos g hg U h hh hdiv u val T target a b
  · exact lift_over_open hnorm k g (h a) (hh a) invertible (unit a) (val a)
      (target a) Z z hz τ (by unfold Reads; rw [map_pow]; exact hτ.symm)

end AlgebraicGeometry

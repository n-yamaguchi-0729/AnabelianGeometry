/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.CategoryTheory.Sites.Canonical
public import Mathlib.CategoryTheory.Sites.Over

/-!
# Presheaves on a slice with arbitrary value universe

The slice sections over a fixed arrow embed into the total space. We
construct the action from restriction along the forgetful functor, and
test both representability and descent using these embeddings.
-/

@[expose] public section

open CategoryTheory Category Opposite

namespace CategoryTheory.Functor

universe w v u

variable {C : Type u} [Category.{v} C] {S : C} (G : (Over S)ᵒᵖ ⥤ Type w)

/-- The disjoint union of the fibres, without changing their universe. -/
abbrev OverTotal (T : C) := Sigma fun f : T ⟶ S => G.obj (op (Over.mk f))

variable {G}

lemma map_op_apply_eq_of_left_eq {A B : Over S} (k k' : A ⟶ B)
    (h : k.left = k'.left) (x : G.obj (op B)) :
    G.map k.op x = G.map k'.op x :=
  congrArg (fun f : A ⟶ B => G.map f.op x) (Over.OverMorphism.ext h)

lemma map_op_apply_eq_self {A : Over S} (k : A ⟶ A) (h : k.left = 𝟙 _) (x : G.obj (op A)) :
    G.map k.op x = x :=
  (map_op_apply_eq_of_left_eq k (𝟙 A) h x).trans (by rw [op_id, Functor.map_id_apply])

lemma map_op_map_op_apply {A B B' : Over S} (k : A ⟶ B) (k' : B ⟶ B') (x : G.obj (op B')) :
    G.map k.op (G.map k'.op x) = G.map (k ≫ k').op x :=
  by rw [op_comp, Functor.map_comp_apply]

lemma map_op_map_op_apply_eq_map_op {A B B' : Over S} (k : A ⟶ B) (k' : B ⟶ B') (l : A ⟶ B')
    (h : (k ≫ k').left = l.left) (x : G.obj (op B')) :
    G.map k.op (G.map k'.op x) = G.map l.op x :=
  (map_op_map_op_apply k k' x).trans (map_op_apply_eq_of_left_eq _ _ h x)

lemma map_op_map_op_apply_eq_self {A B : Over S} (k : A ⟶ B) (k' : B ⟶ A) (h : (k ≫ k').left = 𝟙 _)
    (x : G.obj (op A)) : G.map k.op (G.map k'.op x) = x :=
  (map_op_map_op_apply_eq_map_op k k' (𝟙 A) h x).trans (by rw [op_id, Functor.map_id_apply])

lemma map_op_map_op_map_op_apply_eq_self {A B B' : Over S} (k : A ⟶ B) (k' : B ⟶ B') (k'' : B' ⟶ A)
    (h : (k ≫ k' ≫ k'').left = 𝟙 _) (x : G.obj (op A)) :
    G.map k.op (G.map k'.op (G.map k''.op x)) = x :=
  (congrArg (G.map k.op) (map_op_map_op_apply k' k'' x)).trans
    (map_op_map_op_apply_eq_self k _ h x)

/-- Equality of the underlying composites suffices for presheaves on a slice. -/
lemma map_op_map_op_apply_eq_of_left_eq {A B B' D : Over S}
    (k : A ⟶ B) (k' : B ⟶ B') (l : A ⟶ D) (l' : D ⟶ B')
    (h : (k ≫ k').left = (l ≫ l').left) (x : G.obj (op B')) :
    G.map k.op (G.map k'.op x) = G.map l.op (G.map l'.op x) :=
  (map_op_map_op_apply_eq_map_op k k' (l ≫ l') h x).trans (map_op_map_op_apply l l' x).symm

namespace OverTotal

variable {T : C} {A B : Over S}

/-- Pull a section back to the total space, specifying its base independently. -/
def along (f : T ⟶ A.left) (t : T ⟶ S) (comm : f ≫ A.hom = t)
    (x : G.obj (op A)) : G.OverTotal T :=
  ⟨t, G.map (Over.homMk f comm : Over.mk t ⟶ A).op x⟩

/-- Collapse two consecutive restrictions in the total presheaf. -/
theorem compose (f : T ⟶ A.left) (g : A ⟶ B) (x : G.obj (op B))
    {t t' : T ⟶ S} (h : f ≫ A.hom = t) (h' : (f ≫ g.left) ≫ B.hom = t') :
    along f t h (G.map g.op x) = along (f ≫ g.left) t' h' x := by
  have eq : t = t' := h.symm.trans ((congrArg (f ≫ ·) (Over.w g).symm).trans
    ((assoc _ _ _).symm.trans h'))
  cases eq
  exact congrArg (fun y => (⟨t, y⟩ : G.OverTotal T))
    (map_op_map_op_apply_eq_map_op _ _ _ rfl x)

/-- Send an element of a fibre to the total presheaf. -/
def ofFibre (T : Over S) (x : G.obj (op T)) : G.OverTotal T.left :=
  along (𝟙 T.left) T.hom (id_comp _) x

@[simp] lemma ofFibre_fst (T : Over S) (x : G.obj (op T)) :
    (ofFibre T x).1 = T.hom := rfl

lemma ofFibre_mk (s : T ⟶ S) (x : G.obj (op (Over.mk s))) :
    ofFibre (Over.mk s) x = ⟨s, x⟩ :=
  congrArg (fun y => (⟨s, y⟩ : G.OverTotal T)) (map_op_apply_eq_self _ rfl x)

/-- Recover the element in the specified fibre. -/
def toFibre (T : Over S) (b : G.OverTotal T.left) (hb : b.1 = T.hom) : G.obj (op T) :=
  G.map (Over.homMk (𝟙 T.left) ((id_comp b.1).trans hb) : T ⟶ Over.mk b.1).op b.2

lemma toFibre_congr (T : Over S) {b b' : G.OverTotal T.left}
    (h : b = b') (hb : b.1 = T.hom)
    (hb' : b'.1 = T.hom) : toFibre T b hb = toFibre T b' hb' := by
  cases h
  rfl

lemma toFibre_ofFibre (T : Over S) (x : G.obj (op T)) :
    toFibre T (ofFibre T x) rfl = x :=
  map_op_map_op_apply_eq_self _ _ (id_comp (𝟙 T.left)) x

theorem ofFibre_injective (T : Over S) : Function.Injective (ofFibre (G := G) T) :=
  fun x y eq => (toFibre_ofFibre T x).symm.trans
    ((toFibre_congr T eq rfl rfl).trans (toFibre_ofFibre T y))

lemma ext' {a b : G.OverTotal T} (h₁ : a.1 = b.1)
    (h₂ : G.map (Over.homMk (𝟙 T) ((id_comp a.1).trans h₁) :
      Over.mk b.1 ⟶ Over.mk a.1).op a.2 = b.2) : a = b :=
  by
    rcases a with ⟨t, x⟩
    rcases b with ⟨u, y⟩
    change t = u at h₁
    cases h₁
    exact congrArg (fun z => (⟨t, z⟩ : G.OverTotal T))
      ((map_op_apply_eq_self _ rfl x).symm.trans h₂)

lemma ofFibre_toFibre (T : Over S) (b : G.OverTotal T.left) (hb : b.1 = T.hom) :
    ofFibre T (toFibre T b hb) = b := by
  apply ext' hb.symm
  exact map_op_map_op_map_op_apply_eq_self _ _ _
    ((id_comp _).trans (id_comp _)) b.2

end OverTotal

open OverTotal

/-- The total presheaf with its structure map. -/
def overTotal (G : (Over S)ᵒᵖ ⥤ Type w) : Cᵒᵖ ⥤ Type (max w v) where
  obj T := G.OverTotal T.unop
  map f := TypeCat.ofHom fun x => along (A := Over.mk x.1) f.unop (f.unop ≫ x.1) rfl x.2
  map_id T := by
    apply TypeCat.homEquiv.injective
    funext x
    exact OverTotal.ext' (id_comp x.1)
      (map_op_map_op_apply_eq_self _ _ (id_comp (𝟙 T.unop)) x.2)
  map_comp f g := by
    apply TypeCat.homEquiv.injective
    funext x
    exact (OverTotal.compose g.unop
      (Over.homMk f.unop rfl : Over.mk (f.unop ≫ x.1) ⟶ Over.mk x.1) x.2 rfl rfl).symm

@[simp] lemma overTotal_map_fst {T T' : Cᵒᵖ} (φ : T ⟶ T') (a : G.overTotal.obj T) :
    (G.overTotal.map φ a).1 = φ.unop ≫ a.1 := rfl

theorem OverTotal.map_ofFibre {A B : Over S} (f : A ⟶ B) (x : G.obj (op B)) :
    G.overTotal.map f.left.op (ofFibre B x) = ofFibre A (G.map f.op x) := by
  apply OverTotal.ext' (Over.w f)
  refine (map_op_map_op_apply _ _ _).trans ?_
  exact map_op_map_op_apply_eq_of_left_eq _ _ _ _ (comp_id (𝟙 A.left ≫ f.left)) x

lemma OverTotal.toFibre_naturality {T T' : Over S} (φ : T ⟶ T')
    (b : G.OverTotal T'.left) (hb : b.1 = T'.hom)
    (hb' : (G.overTotal.map φ.left.op b).1 = T.hom) :
    toFibre T (G.overTotal.map φ.left.op b) hb' = G.map φ.op (toFibre T' b hb) := by
  apply ofFibre_injective T
  erw [ofFibre_toFibre, ← map_ofFibre, ofFibre_toFibre]

namespace RepresentableBy

variable {Y : C} (e : G.overTotal.RepresentableBy Y)

/-- The universal section chooses a map to the base. -/
def overTotalBase : Y ⟶ S := (e.homEquiv (𝟙 Y)).1

lemma overTotal_homEquiv_fst {T : C} (k : T ⟶ Y) : (e.homEquiv k).1 = k ≫ e.overTotalBase :=
  congrArg Sigma.fst (e.homEquiv_eq k)

/-- Restrict the inverse of the representing equivalence to each embedded fibre. -/
def classifyFibre (A : Over S) (x : G.obj (op A)) : A ⟶ Over.mk e.overTotalBase :=
  Over.homMk (e.homEquiv.symm (ofFibre A x)) ((e.overTotal_homEquiv_fst _).symm.trans
    (congrArg Sigma.fst (e.homEquiv.apply_symm_apply _)))

private theorem classifyFibre_eq (A : Over S) (x : G.obj (op A)) :
    e.homEquiv (e.classifyFibre A x).left = ofFibre A x :=
  e.homEquiv.apply_symm_apply _

/-- Each fibre corresponds bijectively to morphisms over its base. -/
theorem classifyFibre_bijective (A : Over S) : Function.Bijective (e.classifyFibre A) := by
  constructor
  · intro x y eq
    apply ofFibre_injective A
    rw [← e.classifyFibre_eq, eq, e.classifyFibre_eq]
  · intro g
    have base : (e.homEquiv g.left).1 = A.hom :=
      (e.overTotal_homEquiv_fst _).trans (Over.w g)
    refine ⟨toFibre A _ base, Over.OverMorphism.ext (e.homEquiv.injective ?_)⟩
    erw [e.classifyFibre_eq, ofFibre_toFibre]

/-- Recover a presheaf on the over category from the total presheaf. -/
noncomputable def ofOverTotal : G.RepresentableBy (Over.mk e.overTotalBase) where
  homEquiv {T} := (Equiv.ofBijective _ (e.classifyFibre_bijective T)).symm
  homEquiv_comp {A B} f g := by
    let E (T : Over S) := Equiv.ofBijective _ (e.classifyFibre_bijective T)
    change (E A).symm (f ≫ g) = G.map f.op ((E B).symm g)
    apply (E A).injective
    rw [Equiv.apply_symm_apply]
    apply Over.OverMorphism.ext
    apply e.homEquiv.injective
    have left : g = e.classifyFibre B ((E B).symm g) := ((E B).apply_symm_apply g).symm
    change e.homEquiv (f.left ≫ g.left) =
      e.homEquiv (e.classifyFibre A (G.map f.op ((E B).symm g))).left
    rw [e.classifyFibre_eq, e.homEquiv_comp, ← map_ofFibre]
    exact congrArg (G.overTotal.map f.left.op) ((congrArg
      (fun h : B ⟶ Over.mk e.overTotalBase => e.homEquiv h.left) left).trans
      (e.classifyFibre_eq _ _))

end RepresentableBy

/-- The fibre of the restriction map can be tested after embedding into the total space. -/
private theorem fibre_test {A B : Over S} {x : G.obj (op B)} {y : G.obj (op A)}
    (f : A ⟶ B) : G.map f.op x = y ↔
      G.overTotal.map f.left.op (ofFibre B x) = ofFibre A y := by
  rw [map_ofFibre]
  exact (ofFibre_injective A).eq_iff.symm

theorem overTotal_isSheaf (G : (Over S)ᵒᵖ ⥤ Type w) (J : GrothendieckTopology C) [J.Subcanonical]
    (hG : Presieve.IsSheaf (J.over S) G) : Presieve.IsSheaf J G.overTotal := by
  intro T R hR x hx
  have base : Presieve.IsSheaf J (yoneda.obj S) :=
    GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable _
  let arrows : Presieve.FamilyOfElements (yoneda.obj S) R.arrows :=
    fun _ f h => (x f h).1
  have compat : arrows.Compatible := by
    intro U V W a b f g hf hg eq
    exact congrArg Sigma.fst (hx a b hf hg eq)
  obtain ⟨s, restrict, unique⟩ := base R hR arrows compat
  let A := Over.mk s
  let sieve := (Sieve.overEquiv A).symm R
  have lift (B : Over S) (f : B ⟶ A) (hf : sieve f) :
      ∃ y : G.obj (op B), ofFibre B y = x f.left hf := by
    have eq : (x f.left hf).1 = B.hom :=
      (show f.left ≫ s = (x f.left hf).1 from restrict f.left hf).symm.trans (Over.w f)
    exact ⟨toFibre B _ eq, ofFibre_toFibre _ _ _⟩
  let y (B : Over S) (f : B ⟶ A) (hf : sieve f) := Classical.choose (lift B f hf)
  have hy (B : Over S) (f : B ⟶ A) (hf : sieve f) : ofFibre B (y B f hf) = x f.left hf :=
    Classical.choose_spec (lift B f hf)
  let family : Presieve.FamilyOfElements G sieve.arrows := fun B f hf => y B f hf
  have consistent : family.Compatible := by
    intro B C' D a b f g hf hg eq
    apply ofFibre_injective D
    unfold family
    rw [← map_ofFibre, ← map_ofFibre, hy, hy]
    exact hx a.left b.left (f₁ := f.left) (f₂ := g.left) hf hg
      (congrArg (fun m : D ⟶ A => m.left) eq)
  obtain ⟨z, components, uniqueSection⟩ :=
    hG sieve (J.overEquiv_symm_mem_over _ _ hR) family consistent
  refine ⟨ofFibre A z, ?_, ?_⟩
  · intro B f hf
    let m : Over.mk (f ≫ s) ⟶ A := Over.homMk f rfl
    exact ((fibre_test m).mp (components m hf)).trans (hy _ m hf)
  · intro b hb
    have eq : b.1 = s := unique b.1 fun _ f h => congrArg Sigma.fst (hb f h)
    refine (ofFibre_toFibre A b eq).symm.trans (congrArg (ofFibre A) (uniqueSection _ ?_))
    intro B f hf
    apply (fibre_test f).mpr
    erw [ofFibre_toFibre]
    exact (hb f.left hf).trans (hy B f hf).symm

end CategoryTheory.Functor

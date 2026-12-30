/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.MatchedOpen

/-! # Gluing multiplicative equivalences on matched finite Galois fields -/

public section

namespace Nyll.NeukirchUchida.GaloisLevel

open IntermediateField

variable {K L A B : Type*} [Field K] [Field L] [Field A] [Field B]
    [Algebra K A] [Algebra L B] [IsGalois K A] [IsGalois L B]
    {φ : Gal(A/K) ≃ₜ* Gal(B/L)}
    {D E : FiniteGaloisIntermediateField K A}
    {C F : FiniteGaloisIntermediateField L B}

section Relation

variable {R : A → B → Prop}
    (move : ∀ (g : Gal(A/K)) (x : A) (y : B), R x y → R (g x) (φ g y))

include move in
omit [IsGalois K A] [IsGalois L B] in
private theorem action_of_unique (u : ∃! f : D ≃* C, ∀ x : D, R x (f x))
    (g : Gal(A/K)) (x : D) :
    (u.choose (AlgEquiv.restrictNormalHom D.toIntermediateField g x) : B) =
      φ g (u.choose x) := by
  let σ := AlgEquiv.restrictNormalHom D.toIntermediateField g
  let τ := AlgEquiv.restrictNormalHom C.toIntermediateField (φ g)
  let f := u.choose
  have hσ (a : D) : (σ a : A) = g a := g.restrictNormal_commutes D.toIntermediateField a
  have hτ (b : C) : (τ b : B) = φ g b := (φ g).restrictNormal_commutes C.toIntermediateField b
  have he : σ.toMulEquiv.symm.trans (f.trans τ.toMulEquiv) = f := by
    apply u.choose_spec.2
    intro a
    change R a (τ (f (σ.symm a)))
    rw [hτ]
    have h := move g _ _ (u.choose_spec.1 (σ.symm a))
    rw [← hσ, σ.apply_symm_apply] at h
    exact h
  have ha : τ (f (σ.symm (σ x))) = f (σ x) := DFunLike.congr_fun he (σ x)
  rw [σ.symm_apply_apply] at ha
  exact (congrArg (fun y : C ↦ (y : B)) ha.symm).trans (hτ (f x))

include move in
private theorem mem_of_unique (m : Matches φ D C)
    (u : ∃! f : E ≃* F, ∀ x : E, R x (f x)) (x : E) :
    (x : A) ∈ D.toIntermediateField ↔ (u.choose x : B) ∈ C.toIntermediateField := by
  rw [← InfiniteGalois.fixedField_fixingSubgroup D.toIntermediateField,
    ← InfiniteGalois.fixedField_fixingSubgroup C.toIntermediateField,
    mem_fixedField_iff, mem_fixedField_iff]
  constructor
  · intro hx s hs
    obtain ⟨g, rfl⟩ := φ.surjective s
    have he : AlgEquiv.restrictNormalHom E.toIntermediateField g x = x :=
      Subtype.ext ((g.restrictNormal_commutes E.toIntermediateField x).trans
        (hx _ ((m.mem g).mpr hs)))
    rw [← action_of_unique move u, he]
  · intro hx g hg
    have he := hx _ ((m.mem g).mp hg)
    rw [← action_of_unique move u] at he
    have ha := u.choose.injective (Subtype.ext he)
    exact (g.restrictNormal_commutes E.toIntermediateField x).symm.trans
      (congrArg (fun z : E ↦ (z : A)) ha)

include move in
private theorem restrict_of_unique (m : Matches φ D C) (n : Matches φ E F)
    (u : ∃! f : D ≃* C, ∀ x : D, R x (f x))
    (v : ∃! f : E ≃* F, ∀ x : E, R x (f x))
    (h : D ≤ E) (x : D) (y : E) (hxy : (x : A) = y) :
    (u.choose x : B) = v.choose y := by
  let i := inclusion (show D.toIntermediateField ≤ E.toIntermediateField from h)
  let j := inclusion (show C.toIntermediateField ≤ F.toIntermediateField from m.mono n h)
  let f := v.choose
  have hmem := mem_of_unique move m v
  let r : D ≃* C :=
    { toFun := fun a ↦ ⟨f (i a), (hmem (i a)).mp a.property⟩
      invFun := fun b ↦ ⟨f.symm (j b), (hmem (f.symm (j b))).mpr
        (by change (f (f.symm (j b)) : B) ∈ _
            rw [f.apply_symm_apply]
            exact b.property)⟩
      left_inv := fun a ↦ Subtype.ext (congrArg (fun z : E ↦ (z : A))
        (f.symm_apply_apply (i a)))
      right_inv := fun b ↦ Subtype.ext (congrArg (fun z : F ↦ (z : B))
        (f.apply_symm_apply (j b)))
      map_mul' := fun a b ↦ Subtype.ext (congrArg (fun z : F ↦ (z : B))
        (map_mul f (i a) (i b))) }
  have he : r = u.choose := u.choose_spec.2 r fun a ↦ v.choose_spec.1 (i a)
  rw [← he]
  exact congrArg (fun z : E ↦ (f z : B)) (show i x = y from Subtype.ext hxy)

end Relation

variable (φ) (R : A → B → Prop)
    (move : ∀ (g : Gal(A/K)) (x : A) (y : B), R x y → R (g x) (φ g y))
    (u : ∀ (E : FiniteGaloisIntermediateField K A) (F : FiniteGaloisIntermediateField L B),
      Matches φ E F → ∃! f : E ≃* F, ∀ x : E, R x (f x))

include move u in
/-- A Galois-invariant relation determining a unique multiplicative map
at every matched finite level already gives an equivariant multiplicative
map of the whole extensions. No compatibility or equivariance of the
finite maps is assumed. -/
theorem glue_multiplication :
    ∃ f : A ≃* B, (∀ g x, f (g x) = φ g (f x)) ∧ (∀ x, R x (f x)) ∧
      ∀ (E : FiniteGaloisIntermediateField K A) (F : FiniteGaloisIntermediateField L B)
        (m : Matches φ E F) (x : E), f x = ((u E F m).choose x : B) := by
  classical
  choose J hj using exists_match φ
  let I (x : A) := FiniteGaloisIntermediateField.adjoin K ({x} : Set A)
  let y (x : A) : I x := ⟨x, FiniteGaloisIntermediateField.adjoin_simple_le_iff.mp le_rfl⟩
  let f (x : A) : B := (u (I x) _ (hj (I x))).choose (y x)
  have hf (E : FiniteGaloisIntermediateField K A) (F : FiniteGaloisIntermediateField L B)
      (m : Matches φ E F) (x : E) : f x = ((u E F m).choose x : B) :=
    restrict_of_unique move (hj (I x)) m (u (I x) _ (hj (I x))) (u E F m)
      (FiniteGaloisIntermediateField.adjoin_simple_le_iff.mpr x.property) (y x) x rfl
  have pair (a b : A) : ∃ E : FiniteGaloisIntermediateField K A,
      ∃ x y : E, a = x ∧ b = y := by
    let E := I a ⊔ I b
    exact ⟨E, ⟨a, FiniteGaloisIntermediateField.adjoin_simple_le_iff.mp le_sup_left⟩,
      ⟨b, FiniteGaloisIntermediateField.adjoin_simple_le_iff.mp le_sup_right⟩, rfl, rfl⟩
  have hi : Function.Injective f := by
    intro a b
    obtain ⟨E, x, y, rfl, rfl⟩ := pair a b
    rw [hf E _ (hj E), hf E _ (hj E)]
    exact fun h ↦ congrArg (fun z : E ↦ (z : A))
      ((u E _ (hj E)).choose.injective (Subtype.ext h))
  have hs : Function.Surjective f := by
    intro b
    let F := FiniteGaloisIntermediateField.adjoin L ({b} : Set B)
    let z : F := ⟨b, FiniteGaloisIntermediateField.adjoin_simple_le_iff.mp le_rfl⟩
    obtain ⟨E, hm⟩ := exists_match φ.symm F
    have m : Matches φ E F := hm.symm
    obtain ⟨x, hx⟩ := (u E F m).choose.surjective z
    exact ⟨x, (hf E F m x).trans (congrArg (fun t : F ↦ (t : B)) hx)⟩
  let e : A ≃* B :=
    { Equiv.ofBijective f ⟨hi, hs⟩ with
      map_mul' := by
        intro a b
        obtain ⟨E, x, y, rfl, rfl⟩ := pair a b
        change f ((x * y : E) : A) = f x * f y
        rw [hf E _ (hj E), hf E _ (hj E), hf E _ (hj E), map_mul]
        rfl }
  refine ⟨e, ?_, fun x ↦ (u (I x) _ (hj (I x))).choose_spec.1 (y x), hf⟩
  intro g x
  let t := AlgEquiv.restrictNormalHom (I x).toIntermediateField g (y x)
  have ht : (t : A) = g x := g.restrictNormal_commutes (I x).toIntermediateField (y x)
  change f (g x) = φ g (f x)
  rw [← ht, hf (I x) _ (hj (I x)) t]
  exact action_of_unique move (u (I x) _ (hj (I x))) g (y x)

end Nyll.NeukirchUchida.GaloisLevel

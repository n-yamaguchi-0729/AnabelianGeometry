/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.LocalGeometry.RationalSectionFieldPoints

/-! # The boundary permutation of the lifted residue isomorphism -/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace AnabelianGeometry.WeightFiltration

universe u

private def boundaryEquiv_of_splitFieldSections
    {k : Type u} [Field k] {X U : Scheme.{u}} (j : U ⟶ X)
    {I : Type u} (m : I → (Spec (.of k) ⟶ X))
    (hm : Function.Injective (fun i => m i (IsLocalRing.closedPoint k)))
    (h : (Set.range j)ᶜ = ⋃ i, Set.range (m i)) :
    I ≃ ↥((Set.range j)ᶜ) := by
  let f (i : I) : ↥((Set.range j)ᶜ) := by
    refine ⟨m i (IsLocalRing.closedPoint k), ?_⟩
    rw [h]
    exact Set.mem_iUnion.mpr ⟨i, ⟨_, rfl⟩⟩
  exact Equiv.ofBijective f ⟨fun _ _ hi => hm (congrArg Subtype.val hi), fun x => by
    have hx : x.val ∈ ⋃ i, Set.range (m i) := by rw [← h]; exact x.property
    obtain ⟨i, u, hu⟩ := Set.mem_iUnion.mp hx
    refine ⟨i, Subtype.ext ?_⟩
    change m i (IsLocalRing.closedPoint k) = x.val
    exact (congrArg (m i) (Subsingleton.elim _ u)).trans hu⟩

/-- A residue isomorphism extending to the compactifications permutes the
literal split sections of the two marked curves. -/
theorem exists_markEquiv_of_splitBoundaryIso
    {k : Type u} [Field k] {X Y U V : Scheme.{u}}
    (c : X ⟶ Spec (.of k)) (d : Y ⟶ Spec (.of k))
    (j : U ⟶ X) (i : V ⟶ Y) (C : X ≅ Y) (F : U ≅ V)
    (hC : C.hom ≫ d = c) (hF : F.hom ≫ i = j ≫ C.hom)
    {I J : Type u} (m : I → (Spec (.of k) ⟶ X)) (n : J → (Spec (.of k) ⟶ Y))
    (hm : ∀ s, m s ≫ c = 𝟙 _) (hn : ∀ s, n s ≫ d = 𝟙 _)
    (hmInj : Function.Injective (fun s => m s (IsLocalRing.closedPoint k)))
    (hnInj : Function.Injective (fun s => n s (IsLocalRing.closedPoint k)))
    (hX : (Set.range j)ᶜ = ⋃ s, Set.range (m s))
    (hY : (Set.range i)ᶜ = ⋃ s, Set.range (n s)) :
    ∃ τ : I ≃ J, ∀ s, m s ≫ C.hom = n (τ s) := by
  let Xb := (Set.range j)ᶜ
  let Yb := (Set.range i)ᶜ
  have hB (x : X) : x ∈ Xb ↔ C.hom x ∈ Yb := by
    change x ∉ Set.range j ↔ C.hom x ∉ Set.range i
    apply not_congr
    constructor
    · rintro ⟨u, rfl⟩
      exact ⟨F.hom u, congrArg (fun g : U ⟶ Y => g u) hF⟩
    · rintro ⟨v, hv⟩
      obtain ⟨u, rfl⟩ := F.hom.homeomorph.surjective v
      exact ⟨u, C.hom.homeomorph.injective
        ((congrArg (fun g : U ⟶ Y => g u) hF).symm.trans hv)⟩
  let p := boundaryEquiv_of_splitFieldSections j m hmInj hX
  let q := boundaryEquiv_of_splitFieldSections i n hnInj hY
  let E : Xb ≃ Yb := C.hom.homeomorph.toEquiv.subtypeEquiv hB
  let τ := (p.trans E).trans q.symm
  refine ⟨τ, fun s => ?_⟩
  have hz : (m s ≫ C.hom) (IsLocalRing.closedPoint k) = n (τ s) (IsLocalRing.closedPoint k) :=
    congrArg Subtype.val (q.apply_symm_apply (E (p s))).symm
  have hbase : (m s ≫ C.hom) ≫ d = 𝟙 _ := by rw [Category.assoc, hC, hm]
  simpa only [Category.id_comp] using Scheme.fieldPoint_eq_comp_rationalSection_of_center_eq
    d (n (τ s)) (hn (τ s)) (𝟙 _) (m s ≫ C.hom) hbase hz

end AnabelianGeometry.WeightFiltration

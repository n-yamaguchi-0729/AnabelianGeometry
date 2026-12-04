/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.GroupTheory.GroupAction.Basic
public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.GroupTheory.DoubleCoset
public import Mathlib.Tactic.Group
public import Mathlib.Algebra.Group.Subgroup.Basic
public import Nyll.ProCGroups.Abelian.TopologicalAbelianization

/-! # Naturality of cusp orbits under matched geometric subgroups -/

@[expose] public section

noncomputable section

namespace AnabelianGeometry.CuspidalInertia

variable {E F T U : Type*} [Group E] [Group F] [MulAction E T] [MulAction F U]

/-- An equivariant equivalence of cusp lifts descends to matched subgroup orbits. -/
def cuspOrbitEquiv (φ : E ≃* F) (τ : T ≃ U)
    (he : ∀ (γ : E) (t : T), τ (γ • t) = φ γ • τ t)
    (H : Subgroup E) (K : Subgroup F) (h : H.map φ.toMonoidHom = K) :
    MulAction.orbitRel.Quotient H T ≃ MulAction.orbitRel.Quotient K U := by
  let f : MulAction.orbitRel.Quotient H T → MulAction.orbitRel.Quotient K U :=
    Quotient.map' τ (by
      intro a b hab
      obtain ⟨v, hv⟩ := MulAction.orbitRel_apply.mp hab
      apply MulAction.orbitRel_apply.mpr
      exact ⟨⟨φ v, h.le ⟨v, v.property, rfl⟩⟩, (he v b).symm.trans (congrArg τ hv)⟩)
  apply Equiv.ofBijective f
  constructor
  · intro a b
    refine Quotient.inductionOn₂ a b ?_
    intro x y hxy
    have ht : MulAction.orbitRel K U (τ x) (τ y) := Quotient.exact hxy
    obtain ⟨v, hv⟩ := MulAction.orbitRel_apply.mp ht
    obtain ⟨w, hw, hval⟩ := h.ge v.property
    apply Quotient.sound
    apply MulAction.orbitRel_apply.mpr
    refine ⟨⟨w, hw⟩, τ.injective ?_⟩
    exact (he w y).trans ((congrArg (· • τ y) hval).trans hv)
  · intro u
    refine Quotient.inductionOn u ?_
    intro x
    obtain ⟨t, rfl⟩ := τ.surjective x
    exact ⟨Quotient.mk (MulAction.orbitRel H T) t, rfl⟩

variable (φ : E ≃* F) (τ : T ≃ U)
  (he : ∀ (γ : E) (t : T), τ (γ • t) = φ γ • τ t)

@[simp] theorem cuspOrbitEquiv_mk
    (H : Subgroup E) (K : Subgroup F) (h : H.map φ.toMonoidHom = K) (t : T) :
    cuspOrbitEquiv φ τ he H K h (Quotient.mk (MulAction.orbitRel H T) t) =
      Quotient.mk (MulAction.orbitRel K U) (τ t) := rfl

/-- The map from the covering boundary to the base boundary is the
forgetful map on geometric lift orbits. -/
def cuspOrbitProjection {H G : Subgroup E} (hHG : H ≤ G) :
    MulAction.orbitRel.Quotient H T → MulAction.orbitRel.Quotient G T :=
  Quotient.map' id (by
    intro a b hab
    obtain ⟨v, hv⟩ := MulAction.orbitRel_apply.mp hab
    exact MulAction.orbitRel_apply.mpr ⟨⟨v, hHG v.property⟩, hv⟩)

/-- The correspondence of lifts commutes with the boundary projection. -/
theorem cuspOrbitEquiv_projection
    {H G : Subgroup E} {K L : Subgroup F} (hHG : H ≤ G) (hKL : K ≤ L)
    (hHK : H.map φ.toMonoidHom = K) (hGL : G.map φ.toMonoidHom = L)
    (x : MulAction.orbitRel.Quotient H T) :
    cuspOrbitProjection hKL (cuspOrbitEquiv φ τ he H K hHK x) =
      cuspOrbitEquiv φ τ he G L hGL (cuspOrbitProjection hHG x) :=
  Quotient.inductionOn x (fun _ => rfl)

/-- An element normalizing the geometric subgroup acts on its cusp orbits. -/
def cuspOrbitTranslate (H : Subgroup E) (γ : E) (hγ : γ ∈ Subgroup.normalizer (H : Set E)) :
    MulAction.orbitRel.Quotient H T → MulAction.orbitRel.Quotient H T :=
  Quotient.map' (γ • ·) (by
    intro a b hab
    obtain ⟨v, hv⟩ := MulAction.orbitRel_apply.mp hab
    apply MulAction.orbitRel_apply.mpr
    refine ⟨⟨γ * v * γ⁻¹, (Subgroup.mem_normalizer_iff.mp hγ v).mp v.property⟩, ?_⟩
    change (γ * (v : E) * γ⁻¹) • (γ • b) = γ • a
    rw [← mul_smul, mul_assoc, inv_mul_cancel, mul_one, mul_smul]
    exact congrArg (γ • ·) hv)

/-- The cusp correspondence intertwines the actions of corresponding
arithmetic elements and corresponding geometric deck elements. -/
theorem cuspOrbitEquiv_translate
    (H : Subgroup E) (K : Subgroup F) (hHK : H.map φ.toMonoidHom = K)
    (γ : E) (hγ : γ ∈ Subgroup.normalizer (H : Set E))
    (hφγ : φ γ ∈ Subgroup.normalizer (K : Set F))
    (x : MulAction.orbitRel.Quotient H T) :
    cuspOrbitEquiv φ τ he H K hHK (cuspOrbitTranslate H γ hγ x) =
      cuspOrbitTranslate K (φ γ) hφγ (cuspOrbitEquiv φ τ he H K hHK x) :=
  Quotient.inductionOn x (fun t => congrArg (Quotient.mk (MulAction.orbitRel K U)) (he γ t))

/-- The action on cusp orbits is independent of the chosen lift modulo the
subgroup defining those orbits. -/
theorem cuspOrbitTranslate_eq_of_mul_inv_mem
    (H : Subgroup E) (γ δ : E)
    (hγ : γ ∈ Subgroup.normalizer (H : Set E))
    (hδ : δ ∈ Subgroup.normalizer (H : Set E)) (h : γ * δ⁻¹ ∈ H)
    (x : MulAction.orbitRel.Quotient H T) :
    cuspOrbitTranslate H γ hγ x = cuspOrbitTranslate H δ hδ x := by
  refine Quotient.inductionOn x ?_
  intro t
  apply Quotient.sound
  apply MulAction.orbitRel_apply.mpr
  refine ⟨⟨γ * δ⁻¹, h⟩, ?_⟩
  change (γ * δ⁻¹) • (δ • t) = γ • t
  rw [← mul_smul, inv_mul_cancel_right]

variable {G : Type*} [Group G] [MulAction G T]

/-- The orbits of a covering subgroup in a single geometric cusp fibre
are the double cosets of the covering subgroup and the cusp stabilizer. -/
def cuspCoverOrbitFiberEquiv (H : Subgroup G) (t : T) :
    DoubleCoset.Quotient (H : Set G) (MulAction.stabilizer G t : Set G) ≃
      MulAction.orbitRel.Quotient H (MulAction.orbit G t) := by
  let I := MulAction.stabilizer G t
  let a (g : G) : MulAction.orbit G t := ⟨g • t, ⟨g, rfl⟩⟩
  have hrel (g h : G) : DoubleCoset.setoid (H : Set G) (I : Set G) g h ↔
      MulAction.orbitRel H (MulAction.orbit G t) (a g) (a h) := by
    rw [DoubleCoset.rel_iff]
    constructor
    · rintro ⟨b, hb, d, hd, rfl⟩
      apply Setoid.symm'
      apply MulAction.orbitRel_apply.mpr
      refine ⟨⟨b, hb⟩, Subtype.ext ?_⟩
      change b • (g • t) = (b * g * d) • t
      rw [mul_smul, mul_smul, MulAction.mem_stabilizer_iff.mp hd]
    · intro he
      obtain ⟨b, hb⟩ := MulAction.orbitRel_apply.mp
        (Setoid.symm' (MulAction.orbitRel H (MulAction.orbit G t)) he)
      have ht : (b : G) • (g • t) = h • t := congrArg Subtype.val hb
      refine ⟨b, b.property, ((b : G) * g)⁻¹ * h, ?_, ?_⟩
      · apply MulAction.mem_stabilizer_iff.mpr
        calc
          (((b : G) * g)⁻¹ * h) • t = ((b : G) * g)⁻¹ • (h • t) := mul_smul _ _ _
          _ = ((b : G) * g)⁻¹ • (((b : G) * g) • t) := congrArg (_ • ·)
            (ht.symm.trans (mul_smul _ _ _).symm)
          _ = t := inv_smul_smul _ _
      · exact (mul_inv_cancel_left ((b : G) * g) h).symm
  let f : DoubleCoset.Quotient (H : Set G) (I : Set G) →
      MulAction.orbitRel.Quotient H (MulAction.orbit G t) :=
    Quotient.lift (fun g => Quotient.mk _ (a g))
      (fun g h he => Quotient.sound ((hrel g h).mp he))
  apply Equiv.ofBijective f
  constructor
  · intro b d
    refine Quotient.inductionOn₂ b d ?_
    intro g h he
    exact Quotient.sound ((hrel g h).mpr (Quotient.exact he))
  · intro b
    refine Quotient.inductionOn b ?_
    rintro ⟨_, g, rfl⟩
    exact ⟨DoubleCoset.mk H I g, rfl⟩

@[simp] theorem cuspCoverOrbitFiberEquiv_mk (H : Subgroup G) (t : T) (g : G) :
    cuspCoverOrbitFiberEquiv H t (DoubleCoset.mk H (MulAction.stabilizer G t) g) =
      Quotient.mk (MulAction.orbitRel H (MulAction.orbit G t)) ⟨g • t, ⟨g, rfl⟩⟩ := rfl

/-- Choosing one lift in each geometric orbit identifies the orbit set for
any covering subgroup with the family of geometric double coset spaces. -/
def cuspCoverOrbitSigmaEquiv
    {S : Type*} (t : S → T)
    (ht : Function.Bijective fun s => Quotient.mk (MulAction.orbitRel G T) (t s))
    (H : Subgroup G) :
    (Σ s : S, DoubleCoset.Quotient (H : Set G) (MulAction.stabilizer G (t s) : Set G)) ≃
      MulAction.orbitRel.Quotient H T := by
  let e : S ≃ MulAction.orbitRel.Quotient G T :=
    Equiv.ofBijective (fun s => Quotient.mk (MulAction.orbitRel G T) (t s)) ht
  let f (s : S) : MulAction.orbit G (t s) ≃ (e s).orbit :=
    Set.equivOfEq (MulAction.orbitRel.Quotient.orbit_mk (t s)).symm
  let fe (s : S) (γ : G) (x : MulAction.orbit G (t s)) :
      f s (γ • x) = MulEquiv.refl G γ • (f s x) := Subtype.ext rfl
  exact (Equiv.sigmaCongrRight (fun s =>
    (cuspCoverOrbitFiberEquiv H (t s)).trans
      (cuspOrbitEquiv (MulEquiv.refl G) (f s) (fe s) H H (Subgroup.map_id H)))).trans
    ((Equiv.sigmaCongrLeft e).trans (MulAction.equivSubgroupOrbits T H).symm)

@[simp] theorem cuspCoverOrbitSigmaEquiv_mk
    {S : Type*} (t : S → T)
    (ht : Function.Bijective fun s => Quotient.mk (MulAction.orbitRel G T) (t s))
    (H : Subgroup G) (s : S) (g : G) :
    cuspCoverOrbitSigmaEquiv t ht H ⟨s, DoubleCoset.mk H (MulAction.stabilizer G (t s)) g⟩ =
      Quotient.mk (MulAction.orbitRel H T) (g • t s) := rfl

end AnabelianGeometry.CuspidalInertia

namespace AnabelianGeometry.CuspidalInertia

open ProCGroups.Abelian

private theorem abelianization_map_conj {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] (I : Subgroup G) (g : G) :
    (I.map (MulAut.conj g).toMonoidHom).map (TopologicalAbelianization.mk G) =
      I.map (TopologicalAbelianization.mk G) := by
  let f := TopologicalAbelianization.mk G
  have he : f.comp (MulAut.conj g).toMonoidHom = f := by
    apply MonoidHom.ext
    intro x
    change f (g * x * g⁻¹) = f x
    rw [map_mul, map_mul, map_inv, mul_comm (f g), mul_inv_cancel_right]
  rw [Subgroup.map_map, he]

/-- A geometric conjugacy match supplied by the inverse isomorphism
gives the corresponding match for the original isomorphism. -/
theorem subgroup_map_eq_conj_of_symm
    {G H : Type*} [Group G] [Group H] (φ : G ≃* H) (I : Subgroup G) (J : Subgroup H)
    (g : G) (h : J.map φ.symm.toMonoidHom = I.map (MulAut.conj g).toMonoidHom) :
    I.map φ.toMonoidHom = J.map (MulAut.conj (φ g)⁻¹).toMonoidHom := by
  let f := (MulAut.conj (φ g)⁻¹).toMonoidHom
  have hl : f.comp (φ.toMonoidHom.comp φ.symm.toMonoidHom) = f := by
    ext x
    change f (φ (φ.symm x)) = f x
    rw [φ.apply_symm_apply]
  have hr : f.comp (φ.toMonoidHom.comp (MulAut.conj g).toMonoidHom) =
      φ.toMonoidHom := by
    ext x
    change (φ g)⁻¹ * φ (g * x * g⁻¹) * ((φ g)⁻¹)⁻¹ = φ x
    simp only [map_mul, map_inv, inv_inv]
    group
  have he := congrArg (fun K : Subgroup G => (K.map φ.toMonoidHom).map f) h
  simp only [Subgroup.map_map] at he
  exact ((congrArg (J.map) hl).symm.trans
    (he.trans (congrArg (I.map) hr))).symm

/-- The subgroup at a cusp lift determines both its downstairs cusp and
its coset in the original geometric group. -/
theorem cuspInertia_conj_eq_iff
    {G S : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (I : S → Subgroup G)
    (hsep : Function.Injective fun s => (I s).map (TopologicalAbelianization.mk G))
    (hnorm : ∀ s, Subgroup.normalizer (I s : Set G) = I s)
    (s t : S) (g h : G) :
    (I s).map (MulAut.conj g).toMonoidHom = (I t).map (MulAut.conj h).toMonoidHom ↔
      s = t ∧ h⁻¹ * g ∈ I s := by
  have hcomp (a b : G) : (MulAut.conj a).toMonoidHom.comp (MulAut.conj b).toMonoidHom =
      (MulAut.conj (a * b)).toMonoidHom := by
    apply MonoidHom.ext
    intro x
    change a * (b * x * b⁻¹) * a⁻¹ = (a * b) * x * (a * b)⁻¹
    group
  constructor
  · intro he
    have hs : s = t := hsep ((abelianization_map_conj (I s) g).symm.trans
      ((congrArg (fun J => J.map (TopologicalAbelianization.mk G)) he).trans
        (abelianization_map_conj (I t) h)))
    subst t
    have hh := congrArg (fun J : Subgroup G => J.map (MulAut.conj h⁻¹).toMonoidHom) he
    rw [Subgroup.map_map, Subgroup.map_map, hcomp, hcomp, inv_mul_cancel] at hh
    have hOne : (I s).map (MulAut.conj (1 : G)).toMonoidHom = I s := by
      rw [show (MulAut.conj (1 : G)).toMonoidHom = MonoidHom.id G by
        ext x
        change (1 : G) * x * 1⁻¹ = x
        rw [one_mul, inv_one, mul_one]]
      exact Subgroup.map_id (I s)
    rw [hOne] at hh
    have hz := Subgroup.mem_normalizer_iff_map_conj_eq.mpr hh
    exact ⟨rfl, hnorm s ▸ hz⟩
  · rintro ⟨rfl, hg⟩
    have he := Subgroup.mem_normalizer_iff_map_conj_eq.mp ((hnorm s).symm ▸ hg)
    change (I s).map (MulAut.conj (h⁻¹ * g)).toMonoidHom = I s at he
    have hh := congrArg (fun J : Subgroup G => J.map (MulAut.conj h).toMonoidHom) he
    rw [Subgroup.map_map, hcomp, ← mul_assoc, mul_inv_cancel, one_mul] at hh
    exact hh

/-- Matching the conjugacy classes of inertia induces a unique bijection
of downstairs cusp labels. -/
theorem existsUnique_cuspLabelEquiv_of_inertia
    {G H S T : Type*} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
    [IsTopologicalGroup G] [IsTopologicalGroup H]
    (φ : G ≃ₜ* H) (I : S → Subgroup G) (J : T → Subgroup H)
    (hI : Function.Injective fun s => (I s).map (TopologicalAbelianization.mk G))
    (hJ : Function.Injective fun t => (J t).map (TopologicalAbelianization.mk H))
    (hf : ∀ s, ∃ t g, (I s).map φ.toMonoidHom = (J t).map (MulAut.conj g).toMonoidHom)
    (hb : ∀ t, ∃ s g, (I s).map φ.toMonoidHom = (J t).map (MulAut.conj g).toMonoidHom) :
    ∃! τ : S ≃ T, ∀ s, ∃ g,
      (I s).map φ.toMonoidHom = (J (τ s)).map (MulAut.conj g).toMonoidHom := by
  classical
  let A (s : S) := ((I s).map φ.toMonoidHom).map (TopologicalAbelianization.mk H)
  let B (t : T) := (J t).map (TopologicalAbelianization.mk H)
  have hA : Function.Injective A := by
    let f := TopologicalAbelianization.congr φ
    have he : (TopologicalAbelianization.mk H).comp φ.toMonoidHom =
        f.toMonoidHom.comp (TopologicalAbelianization.mk G) :=
      MonoidHom.ext (fun x => (TopologicalAbelianization.congr_apply_mk φ x).symm)
    intro a b h
    apply hI
    apply Subgroup.map_injective (f := f.toMonoidHom) f.injective
    rw [Subgroup.map_map, Subgroup.map_map, ← he, ← Subgroup.map_map, ← Subgroup.map_map]
    exact h
  have hmatch (s : S) (t : T) (g : H)
      (h : (I s).map φ.toMonoidHom = (J t).map (MulAut.conj g).toMonoidHom) :
      A s = B t :=
    (congrArg (fun L => L.map (TopologicalAbelianization.mk H)) h).trans
      (abelianization_map_conj (J t) g)
  choose f g hf' using hf
  let τ := Equiv.ofBijective f ⟨fun s t h => hA
    ((hmatch s (f s) (g s) (hf' s)).trans
      ((congrArg B h).trans (hmatch t (f t) (g t) (hf' t)).symm)), fun t => by
    obtain ⟨s, a, ha⟩ := hb t
    exact ⟨s, hJ ((hmatch s (f s) (g s) (hf' s)).symm.trans (hmatch s t a ha))⟩⟩
  refine ⟨τ, (fun s => ⟨g s, hf' s⟩), ?_⟩
  intro u hu
  apply Equiv.ext
  intro s
  obtain ⟨a, ha⟩ := hu s
  exact hJ ((hmatch s (u s) a ha).symm.trans (hmatch s (f s) (g s) (hf' s)))

/-- Geometric inner conjugation of the target isomorphism leaves the
induced correspondence on downstairs cusps unchanged. -/
theorem cuspLabelEquiv_eq_of_target_conj
    {G H S T : Type*} [Group G] [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    (f f' : G →* H) (a : H) (hf : f' = (MulAut.conj a).toMonoidHom.comp f)
    (I : S → Subgroup G) (J : T → Subgroup H)
    (hJ : Function.Injective fun t => (J t).map (TopologicalAbelianization.mk H))
    (τ τ' : S ≃ T)
    (hτ : ∀ s, ∃ g : H, (I s).map f = (J (τ s)).map (MulAut.conj g).toMonoidHom)
    (hτ' : ∀ s, ∃ g : H, (I s).map f' = (J (τ' s)).map (MulAut.conj g).toMonoidHom) :
    τ = τ' := by
  apply Equiv.ext
  intro s
  apply hJ
  obtain ⟨g, hg⟩ := hτ s
  obtain ⟨g', hg'⟩ := hτ' s
  let b := TopologicalAbelianization.mk H
  calc
    (J (τ s)).map b = ((I s).map f).map b :=
      (abelianization_map_conj (J (τ s)) g).symm.trans
        (congrArg (fun L => L.map b) hg).symm
    _ = ((I s).map f').map b := by
      rw [hf, ← Subgroup.map_map, abelianization_map_conj]
    _ = (J (τ' s)).map b :=
      (congrArg (fun L => L.map b) hg').trans (abelianization_map_conj (J (τ' s)) g')

/-- A correspondence of the original cusp lines is equivariant whenever
the arithmetic comparison intertwines the two actions on those lines. -/
theorem cuspLabelEquiv_smul_of_lines
    {A B S T Γ : Type*} [CommGroup A] [CommGroup B] [Group Γ]
    [MulAction Γ S] [MulAction Γ T]
    (e : A ≃* B) (I : S → Subgroup A) (J : T → Subgroup B)
    (hJ : Function.Injective J) (τ : S ≃ T)
    (hτ : ∀ s, (I s).map e.toMonoidHom = J (τ s))
    (f : Γ → MulAut A) (g : Γ → MulAut B)
    (he : ∀ (σ : Γ) a, e (f σ a) = g σ (e a))
    (hI : ∀ σ s, I (σ • s) = (I s).map (f σ).toMonoidHom)
    (hG : ∀ σ t, J (σ • t) = (J t).map (g σ).toMonoidHom)
    (σ : Γ) (s : S) :
    τ (σ • s) = σ • τ s := by
  apply hJ
  rw [← hτ, hI, Subgroup.map_map, hG, ← hτ, Subgroup.map_map]
  exact congrArg (fun f => (I s).map f) (MonoidHom.ext (he σ))

end AnabelianGeometry.CuspidalInertia

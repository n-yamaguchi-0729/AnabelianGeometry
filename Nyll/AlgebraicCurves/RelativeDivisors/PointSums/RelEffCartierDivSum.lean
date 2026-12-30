/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.Limits
public import Nyll.AlgebraicCurves.RelativeDivisors.Cartier.RelEffCartierDiv
public import Nyll.AlgebraicCurves.RelativeDivisors.PointSums.RelEffCartierDivOfPoint
public import Nyll.AlgebraicCurves.Hilbert.SymmetricPowerData

/-! # Ordered tuples, their point ideals and the empty family -/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

variable {𝒞 S : Scheme.{u}} (f : 𝒞 ⟶ S) (r : ℕ)

/-- The ordered parameter scheme of the tuple. -/
noncomputable abbrev fibrePowOver := finFibrePow f r

namespace fibrePowOver

/-- Coordinate of the universal tuple. -/
noncomputable abbrev proj (i : Fin r) := finFibrePow.proj f r i

/-- Common structure morphism of the coordinates. -/
noncomputable abbrev toBase := finFibrePow.toBase f r

@[reassoc (attr := simp)]
theorem proj_comp (i : Fin r) : proj f r i ≫ f = toBase f r :=
  finFibrePow.proj_comp f r i

end fibrePowOver

variable {r} {T : Scheme.{u}} {g : T ⟶ S}

/-- Multiply the Stacks point ideals in the family over the test scheme. -/
noncomputable def prodKerGraph (a : Fin r → (T ⟶ 𝒞)) (ha : ∀ i, a i ≫ f = g) :
    (pullback f g).IdealSheafData :=
  ∏ i, Stacks.Hilbert.pointIdeal (Over.mk f) (Over.mk g) (Over.homMk (a i) (ha i))

theorem prodKerGraph_eq_prod (a : Fin r → (T ⟶ 𝒞)) (ha : ∀ i, a i ≫ f = g) :
    prodKerGraph f a ha = ∏ i, (graphOver f (a i) (ha i)).ker := rfl

@[simp] theorem prodKerGraph_zero (a : Fin 0 → (T ⟶ 𝒞)) (ha : ∀ i, a i ≫ f = g) :
    prodKerGraph f a ha = ⊤ := by
  rw [prodKerGraph_eq_prod, Fin.prod_univ_zero, Scheme.IdealSheafData.one_eq_top]

theorem prodKerGraph_succ (a : Fin (r + 1) → (T ⟶ 𝒞)) (ha : ∀ i, a i ≫ f = g) :
    prodKerGraph f a ha =
      (graphOver f (a 0) (ha 0)).ker * prodKerGraph f (fun i => a i.succ) (fun i => ha i.succ) :=
  Fin.prod_univ_succ (fun i => (graphOver f (a i) (ha i)).ker)

@[simp] theorem prodKerGraph_one (a : Fin 1 → (T ⟶ 𝒞)) (ha : ∀ i, a i ≫ f = g) :
    prodKerGraph f a ha = (graphOver f (a 0) (ha 0)).ker := by
  rw [prodKerGraph_succ, prodKerGraph_zero, ← Scheme.IdealSheafData.one_eq_top, mul_one]

theorem prodKerGraph_comp_equiv (σ : Equiv.Perm (Fin r)) (a : Fin r → (T ⟶ 𝒞))
    (ha : ∀ i, a i ≫ f = g) :
    prodKerGraph f (fun i => a (σ i)) (fun i => ha (σ i)) = prodKerGraph f a ha := by
  rw [prodKerGraph_eq_prod, prodKerGraph_eq_prod]
  exact Fintype.prod_equiv σ _ _ (fun _ => rfl)

/-- Affine evaluation preserves products, including the empty product. -/
noncomputable def evaluateIdeal {X : Scheme.{u}} (U : X.affineOpens) :
    X.IdealSheafData →* Ideal Γ(X, U.val) where
  toFun I := I.ideal U
  map_one' := by
    rw [Scheme.IdealSheafData.one_eq_top, Scheme.IdealSheafData.ideal_top, Pi.top_apply,
      Ideal.one_eq_top]
  map_mul' _ _ := rfl

theorem ideal_prodKerGraph (a : Fin r → (T ⟶ 𝒞)) (ha : ∀ i, a i ≫ f = g)
    (U : (pullback f g).affineOpens) :
    (prodKerGraph f a ha).ideal U = ∏ i, (graphOver f (a i) (ha i)).ker.ideal U :=
  map_prod (evaluateIdeal U) (fun i => (graphOver f (a i) (ha i)).ker) Finset.univ

/-- The kernel relation of the product of graph ideals. -/
def SameDivisor (a : Fin r → (T ⟶ 𝒞)) (ha : ∀ i, a i ≫ f = g)
    (b : Fin r → (T ⟶ 𝒞)) (hb : ∀ i, b i ≫ f = g) : Prop :=
  (Setoid.ker (fun v : Fin r → (pullback f g).IdealSheafData => ∏ i, v i)).r
    (fun i => (graphOver f (a i) (ha i)).ker) (fun i => (graphOver f (b i) (hb i)).ker)

namespace SameDivisor

variable {f} {a b c : Fin r → (T ⟶ 𝒞)} {ha : ∀ i, a i ≫ f = g}
    {hb : ∀ i, b i ≫ f = g} {hc : ∀ i, c i ≫ f = g}

theorem iff : SameDivisor f a ha b hb ↔ prodKerGraph f a ha = prodKerGraph f b hb := Iff.rfl

theorem refl (a : Fin r → (T ⟶ 𝒞)) (ha : ∀ i, a i ≫ f = g) : SameDivisor f a ha a ha :=
  iff.mpr (Eq.refl _)

theorem rfl : SameDivisor f a ha a ha := refl a ha

theorem symm (h : SameDivisor f a ha b hb) : SameDivisor f b hb a ha :=
  iff.mpr (iff.mp h).symm

theorem trans (h₁ : SameDivisor f a ha b hb) (h₂ : SameDivisor f b hb c hc) :
    SameDivisor f a ha c hc :=
  iff.mpr ((iff.mp h₁).trans (iff.mp h₂))

theorem comp_equiv (σ : Equiv.Perm (Fin r)) (a : Fin r → (T ⟶ 𝒞)) (ha : ∀ i, a i ≫ f = g) :
    SameDivisor f (fun i => a (σ i)) (fun i => ha (σ i)) a ha :=
  iff.mpr (prodKerGraph_comp_equiv f σ a ha)

end SameDivisor

/-- A positive rank would force a point on the fibre over the residue field. -/
theorem Scheme.Hom.finrank_eq_zero_of_isEmpty {X Y : Scheme.{u}} (π : X ⟶ Y) [IsEmpty X]
    (y : Y) : π.finrank y = 0 := by
  by_contra ne
  let k := Y.fromSpecResidueField y
  have cover : Surjective (pullback.snd π k) := by
    apply (Scheme.Hom.one_le_finrank_iff_surjective _).mp
    intro z
    change 1 ≤ (pullback.snd π (Y.fromSpecResidueField y)).finrank z
    rw [Scheme.Hom.finrank_pullback_snd, Scheme.fromSpecResidueField_apply]
    exact Nat.pos_of_ne_zero ne
  obtain ⟨z, _⟩ := cover.surj (IsLocalRing.closedPoint (Y.residueField y))
  exact isEmptyElim (pullback.fst π k z)

namespace RelEffCartierDiv

/-- The unit ideal defines the unique object of the rank-zero Hilbert functor. -/
noncomputable def empty (g : T ⟶ S) : RelEffCartierDiv f 0 g :=
  ofFiniteLocallyFreeOfRank f g ⊤ 0
    ((Stacks.Morphisms.isFiniteLocallyFreeOfRank_iff_forall_finrank_eq
      ((⊤ : (pullback f g).IdealSheafData).subschemeι ≫ pullback.snd f g) 0).mpr
        (Scheme.Hom.finrank_eq_zero_of_isEmpty _))

@[simp] theorem empty_I (g : T ⟶ S) : (empty f g).I = ⊤ := rfl

variable {f}

theorem eq_empty (D : RelEffCartierDiv f 0 g) : D = empty f g :=
  RelEffCartierDiv.ext D.I_eq_top_of_degree_zero

instance subsingleton_of_degree_zero : Subsingleton (RelEffCartierDiv f 0 g) :=
  ⟨fun A B => A.eq_empty.trans B.eq_empty.symm⟩

end RelEffCartierDiv

/-- The divisor attached to the universal tuple. -/
noncomputable abbrev fibrePowOver.tautIdeal (r : ℕ) :
    (pullback f (fibrePowOver.toBase f r)).IdealSheafData :=
  prodKerGraph f (fibrePowOver.proj f r) (fibrePowOver.proj_comp f r)

variable {k : Type u} [Field k] {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of k)) (r : ℕ)

theorem fibrePowOver.tautIdeal_eq_prod_ker_lift :
    fibrePowOver.tautIdeal c r = ∏ i : Fin r,
      (pullback.lift (WidePullback.π (fun _ : Fin r => c) i) (𝟙 (finFibrePow c r))
        (by rw [Category.id_comp]; exact WidePullback.π_arrow _ i)).ker :=
  prodKerGraph_eq_prod c (fibrePowOver.proj c r) (fibrePowOver.proj_comp c r)

end AlgebraicGeometry

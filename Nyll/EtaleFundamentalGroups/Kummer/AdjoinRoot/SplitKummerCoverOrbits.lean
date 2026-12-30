/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.Kummer.AdjoinRoot.SplitKummerCoverDescent
public import Mathlib.GroupTheory.GroupAction.Basic

/-! # Decomposition of the invariants of a split cover into orbits -/

@[expose] public section

noncomputable section

open MulAction Polynomial JacobianVarieties.Kummer

namespace EtaleFundamentalGroups.Kummer

universe u v w

variable {R T : Type u} [CommRing R] [CommRing T] [Algebra R T]
  {G : Type v} [Group G] {I : Type w} [MulAction G I]

/-- Restricting to the actual orbits of the factors identifies the equivariant
tuples with the product of the equivariant tuples on individual orbits. -/
def equivariantFunctionsOrbitAlgEquiv (ρ : G →* (T ≃ₐ[R] T)) :
    equivariantFunctionsSubalgebra (I := I) ρ ≃ₐ[R]
      ((ω : orbitRel.Quotient G I) → equivariantFunctionsSubalgebra (I := ω.orbit) ρ) where
  toFun x ω := ⟨fun i ↦ x.val i.val, fun g i ↦ x.property g i.val⟩
  invFun y := ⟨fun i ↦ (y ⟦i⟧).val ⟨i, orbitRel.Quotient.mem_orbit.mpr rfl⟩, by
    intro g i
    let atIndex : (ω : orbitRel.Quotient G I) → (j : I) → ⟦j⟧ = ω → T :=
      fun ω j h ↦ (y ω).val ⟨j, orbitRel.Quotient.mem_orbit.mpr h⟩
    have orbit_eq : (⟦g • i⟧ : orbitRel.Quotient G I) = ⟦i⟧ :=
      orbitRel.Quotient.quotient_smul_eq
    have atIndex_eq (ω : orbitRel.Quotient G I) (j : I) (h : ⟦j⟧ = ω) :
        atIndex ⟦j⟧ j rfl = atIndex ω j h := by
      subst ω
      rfl
    change atIndex ⟦g • i⟧ (g • i) rfl = _
    calc
      _ = atIndex ⟦i⟧ (g • i) orbit_eq := atIndex_eq _ _ orbit_eq
      _ = _ := (y ⟦i⟧).property g ⟨i, orbitRel.Quotient.mem_orbit.mpr rfl⟩⟩
  left_inv x := rfl
  right_inv y := by
    funext ω
    apply Subtype.ext
    funext i
    obtain ⟨i, hi⟩ := i
    have orbit_eq := orbitRel.Quotient.mem_orbit.mp hi
    subst ω
    rfl
  map_mul' x y := rfl
  map_add' x y := rfl
  map_smul' _ _ := rfl

@[simp] theorem equivariantFunctionsOrbitAlgEquiv_apply (ρ : G →* (T ≃ₐ[R] T))
    (x : equivariantFunctionsSubalgebra (I := I) ρ) (ω : orbitRel.Quotient G I)
    (i : ω.orbit) :
    (equivariantFunctionsOrbitAlgEquiv ρ x ω).val i = x.val i.val := rfl

variable [IsDomain R]

/-- The stabilizer of any factor in a Kummer scaling action has a
primitive generator with order dividing the Kummer degree. -/
theorem exists_primitiveRoot_stabilizer_generator {n : ℕ} (hn : 0 < n)
    {J : Type w} [MulAction (rootsOfUnity n R) J] (j : J) :
    ∃ e m : ℕ, n = e * m ∧ 0 < e ∧ 0 < m ∧
      ∃ ζ : rootsOfUnity n R, IsPrimitiveRoot (ζ.val : R) e ∧ ζ • j = j ∧
        ∀ g : rootsOfUnity n R, g • j = j → g ∈ Subgroup.zpowers ζ := by
  let : NeZero n := ⟨hn.ne'⟩
  let H := stabilizer (rootsOfUnity n R) j
  obtain ⟨ζ, hζ⟩ := H.isCyclic_iff_exists_zpowers_eq.mp inferInstance
  let e := orderOf (ζ.val : R)
  have primitive : IsPrimitiveRoot (ζ.val : R) e := IsPrimitiveRoot.orderOf _
  have pow_eq : (ζ.val : R) ^ n = 1 := (mem_rootsOfUnity' n ζ.val).mp ζ.property
  obtain ⟨m, hm⟩ := primitive.dvd_of_pow_eq_one n pow_eq
  have hpos : e * m ≠ 0 := hm ▸ hn.ne'
  obtain ⟨he, hm_pos⟩ := mul_ne_zero_iff.mp hpos
  refine ⟨e, m, hm, Nat.pos_of_ne_zero he, Nat.pos_of_ne_zero hm_pos, ζ, primitive, ?_, ?_⟩
  · apply mem_stabilizer_iff.mp
    change ζ ∈ H
    rw [← hζ]
    exact Subgroup.mem_zpowers ζ
  · intro g hg
    rw [hζ]
    exact mem_stabilizer_iff.mpr hg

/-- Each actual orbit contributes one lower-degree coordinate chart to
the invariant algebra, with the lower degree a positive divisor of the original degree. -/
theorem exists_splitKummerCoverInvariantAlgEquiv_pi (a : R) {n : ℕ} (hn : 0 < n)
    {J : Type w} [MulAction (rootsOfUnity n R) J] :
    let Ω := orbitRel.Quotient (rootsOfUnity n R) J
    ∃ m : Ω → ℕ, (∀ ω, 0 < m ω ∧ m ω ∣ n) ∧
      Nonempty (equivariantFunctionsSubalgebra (I := J) (kummerRootScalingMulHom a n) ≃ₐ[R]
        ((ω : Ω) → AdjoinRoot (X ^ m ω - C a))) := by
  intro Ω
  have local_chart (ω : Ω) :
      ∃ m : ℕ, 0 < m ∧ m ∣ n ∧ Nonempty
        (equivariantFunctionsSubalgebra (I := ω.orbit) (kummerRootScalingMulHom a n) ≃ₐ[R]
          AdjoinRoot (X ^ m - C a)) := by
    let j : ω.orbit := ⟨ω.out, orbitRel.Quotient.mem_orbit.mpr (Quotient.out_eq' ω)⟩
    obtain ⟨e, m, h, he, hm, ζ, primitive, hfix, hgen⟩ :=
      exists_primitiveRoot_stabilizer_generator (R := R) hn j
    refine ⟨m, hm, ⟨e, h.trans (Nat.mul_comm e m)⟩, ?_⟩
    subst n
    exact ⟨splitKummerCoverInvariantAlgEquiv a he hm j ζ primitive hfix hgen⟩
  choose m hpos hdvd hchart using local_chart
  exact ⟨m, fun ω ↦ ⟨hpos ω, hdvd ω⟩, ⟨(equivariantFunctionsOrbitAlgEquiv _).trans
    (AlgEquiv.piCongrRight fun ω ↦ (hchart ω).some)⟩⟩

end EtaleFundamentalGroups.Kummer

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Cohomology.Cech.TwoChart.SectionsFiniteH1
public import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.Tactic.Choose
import Lean.Elab.Tactic.Omega

/-! # Bounding the two projections of the space of matching sections

For generators in a finite submodule E, filter by the first n powers of
the chart coordinate. The coefficients in E whose leading term can be
removed form an ascending chain. Once it stabilizes, a bound after clearing
denominators already bounds the original section. Apply this on both charts.
-/

public section
universe u
namespace TwoChartCech.Sections

section Filtration
variable {R A M : Type u} [CommRing R] [CommRing A] [Algebra R A]
  [AddCommGroup M] [Module A M] [Module R M] [IsScalarTower R A M]

private noncomputable def layer (f : A) (E : Submodule R M) : ℕ → Submodule R M
  | 0 => ⊥
  | n + 1 => layer f E n ⊔ E.map (f ^ n • (LinearMap.id : M →ₗ[R] M))

variable (f : A) (E : Submodule R M)

private theorem increasing : Monotone (layer f E) :=
  monotone_nat_of_le_succ fun n => by rw [layer]; exact le_sup_left

private theorem starts : E ≤ layer f E 1 := by
  intro x hx
  rw [layer]
  refine Submodule.mem_sup.mpr ⟨0, zero_mem _, x, ⟨x, hx, ?_⟩, zero_add _⟩
  change f ^ 0 • x = x
  rw [pow_zero, one_smul]

private theorem shift {n : ℕ} {x : M} (hx : x ∈ layer f E n) : f • x ∈ layer f E (n + 1) := by
  induction n generalizing x with
  | zero =>
    rw [layer, Submodule.mem_bot] at hx
    rw [hx, smul_zero]
    exact zero_mem _
  | succ n ih =>
    rw [layer] at hx
    obtain ⟨u, hu, v, ⟨a, ha, rfl⟩, rfl⟩ := Submodule.mem_sup.mp hx
    rw [smul_add, layer]
    exact Submodule.mem_sup.mpr ⟨_, ih hu, _, ⟨a, ha, by
      change f ^ (n + 1) • a = f • f ^ n • a
      rw [pow_succ', mul_smul]⟩, rfl⟩

private theorem shift_many {n : ℕ} {x : M} (hx : x ∈ layer f E n) (m : ℕ) :
    f ^ m • x ∈ layer f E (n + m) := by
  induction m with
  | zero => rw [pow_zero, one_smul, Nat.add_zero]; exact hx
  | succ m ih => rw [pow_succ', mul_smul]; exact shift f E ih

private theorem finite_layer (finite : E.FG) (n : ℕ) : (layer f E n).FG := by
  induction n with
  | zero => rw [layer]; exact Submodule.fg_bot
  | succ n ih => rw [layer]; exact ih.sup (finite.map _)

private theorem degree_bound [IsNoetherianRing R] (finite : E.FG)
    (exhaust : ∀ x, ∃ n, x ∈ layer f E n) :
    ∃ N, ∀ x : M, (∃ m : ℕ, f ^ m • x ∈ layer f E (m + 1)) → x ∈ layer f E N := by
  have : Module.Finite R E := Module.Finite.of_fg finite
  let leading (n : ℕ) := (layer f E n).comap (f ^ n • E.subtype)
  have mono : Monotone leading := by
    apply monotone_nat_of_le_succ
    intro n x hx
    change f ^ (n + 1) • x.val ∈ layer f E (n + 1)
    rw [pow_succ', mul_smul]
    exact shift f E (show f ^ n • x.val ∈ layer f E n from hx)
  obtain ⟨N, stable⟩ := (monotone_stabilizes_iff_noetherian (R := R) (M := ↥E)).mpr
    inferInstance (⟨leading, mono⟩ : ℕ →o Submodule R E)
  refine ⟨N + 1, fun x hx => ?_⟩
  obtain ⟨m, hm⟩ := hx
  obtain ⟨n, hn⟩ := exhaust x
  induction n with
  | zero => exact increasing f E (Nat.zero_le _) hn
  | succ n ih =>
    by_cases low : n ≤ N
    · exact increasing f E (Nat.succ_le_succ low) hn
    apply ih
    rw [layer] at hn
    obtain ⟨u, hu, _, ⟨a, ha, rfl⟩, eq⟩ := Submodule.mem_sup.mp hn
    change u + f ^ n • a = x at eq
    have relation : (⟨a, ha⟩ : E) ∈ leading (n + m) := by
      change f ^ (n + m) • a ∈ layer f E (n + m)
      rw [add_comm n m, pow_add, mul_smul, show f ^ n • a = x - u by rw [← eq, add_sub_cancel_left],
        smul_sub]
      rw [add_comm m n]
      exact (layer f E _).sub_mem (increasing f E (by omega : m + 1 ≤ n + m) hm)
        (shift_many f E hu m)
    have relation' : (⟨a, ha⟩ : E) ∈ leading n := by
      have a₁ : leading N = leading n := stable n (by omega)
      have a₂ : leading N = leading (n + m) := stable _ (by omega)
      rw [← a₁, a₂]
      exact relation
    rw [← eq]
    exact (layer f E n).add_mem hu relation'

end Filtration

section Chart
variable {R A B C M N T : Type u} [CommRing R] [IsNoetherianRing R]
    [CommRing A] [CommRing B] [CommRing C] [Algebra R A] [Algebra R B] [Algebra R C]
    [AddCommGroup M] [AddCommGroup N] [AddCommGroup T]
    [Module R M] [Module R N] [Module R T] [Module A M] [Module B N] [Module C T]
    [IsScalarTower R A M] [IsScalarTower R B N] [IsScalarTower R C T]

private theorem finite_projection (f : A) (g : B) (u v : C) (inv : u * v = 1)
    (r : M →ₗ[R] T) (s : N →ₗ[R] T)
    (left : ∀ (n : ℕ) x, r (f ^ n • x) = u ^ n • r x)
    (right : ∀ y, s (g • y) = v • s y)
    (gen : Module.Finite (Algebra.adjoin R ({f} : Set A)) M)
    (gen' : Module.Finite (Algebra.adjoin R ({g} : Set B)) N)
    (clear : ∀ z, ∃ n : ℕ, u ^ n • z ∈ LinearMap.range r)
    (tors : ∀ x, r x = 0 → ∃ n : ℕ, f ^ n • x = 0) :
    ∃ P : Submodule R M, P.FG ∧ ∀ x y, r x = s y → x ∈ P := by
  classical
  obtain ⟨G, hG⟩ := gen.fg_top
  obtain ⟨H, hH⟩ := gen'.fg_top
  have lifts (i : H) : ∃ n : ℕ, ∃ x, r x = u ^ n • s i.val := clear (s i.val)
  choose n a ha using lifts
  let E := Submodule.span R (G : Set M) ⊔ Submodule.span R (Set.range a)
  have fin : E.FG := (Submodule.fg_span G.finite_toSet).sup
    (Submodule.fg_span (Set.finite_range a))
  have exhaust (x : M) : ∃ n, x ∈ layer f E n := by
    let L := ⨆ n, layer f E n
    have mem (z : M) : z ∈ L ↔ ∃ n, z ∈ layer f E n :=
      Submodule.mem_iSup_of_directed _ (increasing f E).directed_le
    apply (mem x).mp
    refine span_le_of_stable f L ?_ (s := (G : Set M)) ?_ x (hG.symm ▸ Submodule.mem_top)
    · intro z hz
      obtain ⟨k, hk⟩ := (mem z).mp hz
      exact (mem _).mpr ⟨_, shift f E hk⟩
    · intro z hz
      exact (mem _).mpr ⟨1, starts f E (Submodule.mem_sup.mpr ⟨z, Submodule.subset_span hz, 0,
        zero_mem _, add_zero _⟩)⟩
  obtain ⟨d, bound⟩ := degree_bound f E fin exhaust
  let goal (k : ℕ) := ((layer f E (k + 1)).map r).comap (u ^ k • s)
  have mono : Monotone goal := by
    apply monotone_nat_of_le_succ
    intro k y hy
    obtain ⟨x, hx, eq⟩ := Submodule.mem_map.mp (Submodule.mem_comap.mp hy)
    change r x = u ^ k • s y at eq
    refine ⟨f • x, shift f E hx, ?_⟩
    change r (f • x) = u ^ (k + 1) • s y
    have one := left 1 x
    rw [pow_one, pow_one] at one
    rw [one, eq, pow_succ', mul_smul]
  let Q := ⨆ k, goal k
  have test (y : N) : y ∈ Q ↔ ∃ k, y ∈ goal k := Submodule.mem_iSup_of_directed _ mono.directed_le
  have all (y : N) : y ∈ Q := by
    refine span_le_of_stable g Q ?_ (s := (H : Set N)) ?_ y (hH.symm ▸ Submodule.mem_top)
    · intro z hz
      obtain ⟨k, x, hx, eq⟩ := (test _).mp hz
      change r x = u ^ k • s z at eq
      refine (test _).mpr ⟨k + 1, x, increasing f E (Nat.le_succ _) hx, ?_⟩
      change r x = u ^ (k + 1) • s (g • z)
      rw [right, ← mul_smul, pow_succ, mul_assoc, inv, mul_one, eq]
    · intro z hz
      let i : H := ⟨z, hz⟩
      have seed : a i ∈ E := Submodule.mem_sup.mpr
        ⟨0, zero_mem _, a i, Submodule.subset_span ⟨i, rfl⟩, zero_add _⟩
      exact (test z).mpr ⟨n i, a i, increasing f E (by omega : 1 ≤ n i + 1)
        (starts f E seed), ha i⟩
  refine ⟨layer f E d, finite_layer f E fin d, fun x y eq => bound x ?_⟩
  obtain ⟨k, z, hz, value⟩ := (test y).mp (all y)
  change r z = u ^ k • s y at value
  obtain ⟨m, kill⟩ := tors (f ^ k • x - z) (by rw [map_sub, left, eq, value, sub_self])
  rw [smul_sub, sub_eq_zero, ← mul_smul, ← pow_add] at kill
  exact ⟨m + k, by rw [kill, show m + k + 1 = k + 1 + m by omega]; exact shift_many f E hz m⟩

end Chart

theorem finite_H0_of_chartFinite
    {R : Type u} [CommRing R] [IsNoetherianRing R] {𝒰 : TwoChartCech.Cover.{u, u} R}
    (S : TwoChartCech.Sections.{u, u, u} 𝒰)
    (f : 𝒰.A0) (g : 𝒰.A1) (hfg : 𝒰.ρ0 f * 𝒰.ρ1 g = 1)
    (hfin0 : Module.Finite (Algebra.adjoin R ({f} : Set 𝒰.A0)) S.M0)
    (hfin1 : Module.Finite (Algebra.adjoin R ({g} : Set 𝒰.A1)) S.M1)
    (hloc0 : ∀ m : S.M01, ∃ n : ℕ, (𝒰.ρ0 f) ^ n • m ∈ LinearMap.range S.r0)
    (hloc1 : ∀ m : S.M01, ∃ n : ℕ, (𝒰.ρ1 g) ^ n • m ∈ LinearMap.range S.r1)
    (htors0 : ∀ x : S.M0, S.r0 x = 0 → ∃ n : ℕ, f ^ n • x = 0)
    (htors1 : ∀ y : S.M1, S.r1 y = 0 → ∃ n : ℕ, g ^ n • y = 0) :
    Module.Finite R S.H0 := by
  obtain ⟨P, pfin, first⟩ := finite_projection f g _ _ hfg S.r0 S.r1
    (fun n x => by rw [S.r0_smul, map_pow]) (S.r1_smul g) hfin0 hfin1 hloc0 htors0
  obtain ⟨Q, qfin, second⟩ := finite_projection g f _ _ ((mul_comm _ _).trans hfg) S.r1 S.r0
    (fun n y => by rw [S.r1_smul, map_pow]) (S.r0_smul f) hfin1 hfin0 hloc1 htors1
  have : Module.Finite R P := Module.Finite.of_fg pfin
  have : Module.Finite R Q := Module.Finite.of_fg qfin
  have pair (z : S.H0) : S.r1 z.val.2 = S.r0 z.val.1 := by
    have h := LinearMap.mem_ker.mp z.property
    rwa [cechDiff_apply, sub_eq_zero] at h
  let inclusion : S.H0 →ₗ[R] (↥P × ↥Q) :=
    { toFun := fun z => (⟨z.val.1, first _ _ (pair z).symm⟩, ⟨z.val.2, second _ _ (pair z)⟩)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact Module.Finite.of_injective inclusion fun x y eq =>
    Subtype.ext (Prod.ext (congrArg (fun z => z.1.val) eq) (congrArg (fun z => z.2.val) eq))

end TwoChartCech.Sections

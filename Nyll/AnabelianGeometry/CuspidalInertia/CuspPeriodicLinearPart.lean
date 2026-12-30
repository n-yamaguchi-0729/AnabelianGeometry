module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.Algebra.Group.Pi.Lemmas
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Tactic.Group

/-! # The periodic linear part of the cusp-fibre action -/

@[expose] public section

namespace AnabelianGeometry.CuspidalInertia

/-- The proper Tate quotient and the diagonal boundary relation rule out
nontrivial periodic classes in the abelianization modulo one cusp line. -/
theorem eq_one_of_periodic_mod_cuspLine
    {A R V S : Type*} [CommGroup A] [CommGroup R] [CommGroup V] [DecidableEq S]
    (s t₀ : S) (ht₀ : t₀ ≠ s) (b : (S → R) →* A)
    (hdiag : ∀ z, b z = 1 ↔ ∀ i j, z i = z j)
    (hfree : ∀ (x : R) (m : ℕ), 0 < m → x ^ m = 1 → x = 1)
    (π : A →* V) (hboundary : π.ker = b.range)
    (f : MulAut A) (g : MulAut V) (hπ : ∀ x, π (f x) = g (π x))
    (q : ℕ) (hq : 1 < q) (hf : ∀ z, f (b z) = b (z ^ q))
    (hproper : ∀ (m : ℕ), 0 < m → ∀ x : V, (g ^ m) x = x → x = 1) :
    let J := (b.comp (MonoidHom.mulSingle (fun _ : S => R) s)).range
    ∀ (hJ : J.map f.toMonoidHom = J) (m : ℕ), 0 < m → ∀ x : A ⧸ J,
      (QuotientGroup.congr J J f hJ ^ m) x = x → x = 1 := by
  intro J hJ m hm x hx
  let F := QuotientGroup.congr J J f hJ
  let r := QuotientGroup.mk' J
  have hJR : J ≤ b.range := by
    rintro _ ⟨z, rfl⟩
    exact ⟨_, rfl⟩
  have hJker : J ≤ π.ker := hboundary.symm ▸ hJR
  let ψ := QuotientGroup.lift J π hJker
  have hpr (k : ℕ) (a : A) : (F ^ k) (r a) = r ((f ^ k) a) := by
    induction k generalizing a with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ F n, pow_succ f n, MulAut.mul_apply, MulAut.mul_apply]
      exact ih (f a)
  have hπpow (k : ℕ) (a : A) : π ((f ^ k) a) = (g ^ k) (π a) := by
    induction k generalizing a with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ f n, pow_succ g n, MulAut.mul_apply, MulAut.mul_apply, ih, hπ]
  have hfpow (k : ℕ) (z : S → R) : (f ^ k) (b z) = b (z ^ (q ^ k)) := by
    induction k generalizing z with
    | zero => simp only [pow_zero, MulAut.one_apply, pow_one]
    | succ n ih =>
      rw [pow_succ f n, MulAut.mul_apply, hf, ih, ← pow_mul, pow_succ' q n]
  obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective J x
  change (F ^ m) (r a) = r a at hx
  rw [hpr m] at hx
  have hpa : π a = 1 := hproper m hm (π a) (by
    rw [← hπpow m]
    exact congrArg ψ hx)
  obtain ⟨z, rfl⟩ := hboundary ▸ (show a ∈ π.ker from hpa)
  rw [hfpow m] at hx
  have hdom : b (z ^ (q ^ m) / z) ∈ J := by
    have hΔ : b (z ^ (q ^ m)) / b z ∈ J := (QuotientGroup.eq_iff_div_mem (N := J)).mp hx
    simpa only [map_div] using hΔ
  obtain ⟨u, hu⟩ := hdom
  let uₛ := MonoidHom.mulSingle (fun _ : S => R) s u
  have hδ : b ((z ^ (q ^ m) / z) / uₛ) = 1 := by
    rw [map_div, show b uₛ = b (z ^ (q ^ m) / z) from hu, div_self']
  let N := q ^ m - 1
  have hN : 0 < N := Nat.sub_pos_of_lt (one_lt_pow₀ hq hm.ne')
  have hpow (u : R) : u ^ (q ^ m) / u = u ^ N := by
    calc
      _ = u ^ (N + 1 : ℕ) / u := congrArg (fun k : ℕ => u ^ k / u)
        (Nat.sub_add_cancel (one_lt_pow₀ hq hm.ne').le).symm
      _ = _ := by rw [pow_succ u N, div_eq_mul_inv, mul_assoc, mul_inv_cancel, mul_one]
  have hz (i : S) (hi : i ≠ s) : z i = z t₀ := by
    have hd := (hdiag _).mp hδ i t₀
    change z i ^ (q ^ m) / z i / uₛ i = z t₀ ^ (q ^ m) / z t₀ / uₛ t₀ at hd
    rw [show uₛ i = 1 by simp only [MonoidHom.mulSingle_apply, ne_eq, hi, not_false_eq_true,
        Pi.mulSingle_eq_of_ne, uₛ],
        show uₛ t₀ = 1 by simp only [MonoidHom.mulSingle_apply, ne_eq, ht₀, not_false_eq_true,
            Pi.mulSingle_eq_of_ne, uₛ],
      div_one, div_one, hpow, hpow] at hd
    have he : (z i / z t₀) ^ N = 1 := by rw [div_pow, hd, div_self']
    exact div_eq_one.mp (hfree _ N hN he)
  have hrep : z = (fun _ => z t₀) * MonoidHom.mulSingle (fun _ : S => R) s ((z t₀)⁻¹ * z s) := by
    funext i
    by_cases hi : i = s
    · subst i
      simp only [MonoidHom.mulSingle_apply, Pi.mul_apply, Pi.mulSingle_eq_same, mul_inv_cancel_left]
    · simpa [hi] using hz i hi
  have hconst : b (fun _ => z t₀) = 1 := (hdiag _).mpr (fun _ _ => rfl)
  change r (b z) = 1
  apply (QuotientGroup.eq_one_iff (N := J) (b z)).mpr
  rw [hrep, map_mul, hconst, one_mul]
  exact ⟨(z t₀)⁻¹ * z s, rfl⟩

/-- A permutation of the finite boundary is harmless for periodicity.
After one full period of the permutation, the boundary action is scalar. -/
theorem eq_one_of_periodic_mod_cuspLine_of_perm
    {A R V S : Type*} [CommGroup A] [CommGroup R] [CommGroup V] [DecidableEq S] [Finite S]
    (s t₀ : S) (ht₀ : t₀ ≠ s) (b : (S → R) →* A)
    (hdiag : ∀ z, b z = 1 ↔ ∀ i j, z i = z j)
    (hfree : ∀ (x : R) (m : ℕ), 0 < m → x ^ m = 1 → x = 1)
    (π : A →* V) (hboundary : π.ker = b.range)
    (f : MulAut A) (g : MulAut V) (hπ : ∀ x, π (f x) = g (π x))
    (q : ℕ) (hq : 1 < q) (τ : Equiv.Perm S)
    (hf : ∀ z, f (b z) = b (fun i => z (τ⁻¹ i) ^ q))
    (hproper : ∀ (m : ℕ), 0 < m → ∀ x : V, (g ^ m) x = x → x = 1) :
    let J := (b.comp (MonoidHom.mulSingle (fun _ : S => R) s)).range
    ∀ (hJ : J.map f.toMonoidHom = J) (m : ℕ), 0 < m → ∀ x : A ⧸ J,
      (QuotientGroup.congr J J f hJ ^ m) x = x → x = 1 := by
  intro J hJ m hm x hx
  let n := orderOf τ⁻¹
  have hn : 0 < n := orderOf_pos τ⁻¹
  have hπpow (j : ℕ) (a : A) : π ((f ^ j) a) = (g ^ j) (π a) := by
    induction j generalizing a with
    | zero => rfl
    | succ j ih =>
      rw [pow_succ, pow_succ g, MulAut.mul_apply, MulAut.mul_apply, ih, hπ]
  have hfpow (k : ℕ) (z : S → R) :
      (f ^ k) (b z) = b (fun i => z ((τ⁻¹ ^ k) i) ^ (q ^ k)) := by
    induction k generalizing z with
    | zero => simp only [pow_zero, MulAut.one_apply, Equiv.Perm.coe_one, id_eq, pow_one]
    | succ k ih =>
      rw [pow_succ, MulAut.mul_apply, hf, ih]
      apply congrArg b
      funext i
      rw [← pow_mul, ← Equiv.Perm.mul_apply, ← pow_succ', ← pow_succ']
  have hfn (z : S → R) : (f ^ n) (b z) = b (z ^ (q ^ n)) := by
    rw [hfpow, pow_orderOf_eq_one]
    rfl
  let F := QuotientGroup.congr J J f hJ
  let r := QuotientGroup.mk' J
  have hmkn (j : ℕ) (a : A) : (F ^ j) (r a) = r ((f ^ j) a) := by
    induction j generalizing a with
    | zero => rfl
    | succ j ih =>
      rw [pow_succ, pow_succ f, MulAut.mul_apply, MulAut.mul_apply]
      exact ih (f a)
  have hJpow (j : ℕ) : J.map (f ^ j).toMonoidHom = J := by
    induction j with
    | zero =>
      change J.map (MonoidHom.id A) = J
      exact Subgroup.map_id J
    | succ j ih =>
      rw [pow_succ']
      change J.map (f.toMonoidHom.comp (f ^ j).toMonoidHom) = J
      rw [← Subgroup.map_map, ih, hJ]
  have hFpow (j : ℕ) : QuotientGroup.congr J J (f ^ j) (hJpow j) = F ^ j := by
    ext z
    obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective J z
    exact (hmkn j a).symm
  have hxpow : ((F ^ m) ^ n) x = x := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ, MulAut.mul_apply, hx, ih]
  apply eq_one_of_periodic_mod_cuspLine s t₀ ht₀ b hdiag hfree π hboundary
    (f ^ n) (g ^ n) (hπpow n) (q ^ n) (one_lt_pow₀ hq hn.ne') hfn
    (fun j hj a ha => hproper (n * j) (Nat.mul_pos hn hj) a (by rwa [pow_mul]))
    (hJpow n) m hm x
  rw [hFpow, ← pow_mul, Nat.mul_comm n m, pow_mul]
  exact hxpow

/-- An equivariant group comparison carries absence of periodic classes to
the corresponding quotients by invariant lines. -/
theorem eq_one_of_periodic_mod_cuspLine_of_equiv
    {A B : Type*} [CommGroup A] [CommGroup B]
    (I : Subgroup A) (J : Subgroup B) (E : A ≃* B) (hE : I.map E.toMonoidHom = J)
    (f : MulAut A) (g : MulAut B)
    (hf : I.map f.toMonoidHom = I) (hg : J.map g.toMonoidHom = J)
    (h : ∀ x, E (f x) = g (E x))
    (hfix : ∀ n : ℕ, 0 < n → ∀ v : B ⧸ J,
      (QuotientGroup.congr J J g hg ^ n) v = v → v = 1) :
    ∀ n : ℕ, 0 < n → ∀ v : A ⧸ I,
      (QuotientGroup.congr I I f hf ^ n) v = v → v = 1 := by
  let c := QuotientGroup.congr I J E hE
  let a := QuotientGroup.congr I I f hf
  let b := QuotientGroup.congr J J g hg
  have he (v : A ⧸ I) : c (a v) = b (c v) := by
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective I v
    exact congrArg (QuotientGroup.mk' J) (h x)
  have hp (n : ℕ) (v : A ⧸ I) : c ((a ^ n) v) = (b ^ n) (c v) := by
    induction n generalizing v with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ, pow_succ b, MulAut.mul_apply, MulAut.mul_apply, ih, he]
  intro n hn v hv
  apply c.injective
  exact (hfix n hn (c v) ((hp n v).symm.trans (congrArg c hv))).trans c.map_one.symm

/-- The equivalent formulation when the given comparison points from the
group with the known periodicity criterion to the group under study. -/
theorem eq_one_of_periodic_mod_cuspLine_of_equiv_symm
    {A B : Type*} [CommGroup A] [CommGroup B]
    (I : Subgroup A) (J : Subgroup B) (E : B ≃* A) (hE : J.map E.toMonoidHom = I)
    (f : MulAut A) (g : MulAut B) (hf : I.map f.toMonoidHom = I)
    (h : ∀ x, E (g x) = f (E x))
    (hfix : ∀ (hg : J.map g.toMonoidHom = J) (n : ℕ), 0 < n → ∀ v : B ⧸ J,
      (QuotientGroup.congr J J g hg ^ n) v = v → v = 1) :
    ∀ n : ℕ, 0 < n → ∀ v : A ⧸ I,
      (QuotientGroup.congr I I f hf ^ n) v = v → v = 1 := by
  have hE' : I.map E.symm.toMonoidHom = J := by
    have he : E.symm.toMonoidHom.comp E.toMonoidHom = MonoidHom.id B :=
      MonoidHom.ext E.symm_apply_apply
    rw [← hE, Subgroup.map_map, he, Subgroup.map_id]
  have h' (x : A) : E.symm (f x) = g (E.symm x) :=
    E.injective ((E.apply_symm_apply _).trans
      ((congrArg f (E.apply_symm_apply x)).symm.trans (h (E.symm x)).symm))
  have hg : J.map g.toMonoidHom = J := by
    apply Subgroup.map_injective (f := E.toMonoidHom) E.injective
    rw [Subgroup.map_map, show E.toMonoidHom.comp g.toMonoidHom =
      f.toMonoidHom.comp E.toMonoidHom from MonoidHom.ext h, ← Subgroup.map_map, hE, hf]
  exact eq_one_of_periodic_mod_cuspLine_of_equiv I J E.symm hE' f g hf hg h' (hfix hg)

end AnabelianGeometry.CuspidalInertia
